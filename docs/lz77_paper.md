# DEFLATE の LZ77 区切りの最短性を Lean 4 で機械検証する

Hiroshi Sakurai(草稿、2026-12-17)

## 要旨

LZ77 圧縮では、同じデータを表す区切り方が何通りもあり、どれを選ぶかで出力のビット数が変わる。
ビット数を最小にする区切りを最短経路問題として求める方法は古くから知られている。本稿では、
DEFLATE(RFC 1951)を対象に、この方法の結果が最短であることを Lean 4 で証明した。
下界は、自分の区切りのモデルではなく、圧縮器から独立に書いた DEFLATE の仕様を満たす
**すべてのビット列**について述べる。証明したのは次の 2 つである。
(1) 固定ハフマンのブロックだけを使う範囲では、複数ブロックに分けるものも含めて、出力は最短である。
(2) 任意の符号表を 1 組固定したとき、ブロックの中身は最短であり、表せる中身があれば必ず見つける。
調べた範囲では、LZ77 系の圧縮器の出力長の最小性を定理証明器で示した先行例は見つからなかった。
アルゴリズム自体は新しくない。

## 1. はじめに

検証済みの圧縮器の研究は、主に**往復**(展開すると元に戻る)と**形式への適合**を対象にしてきた。
圧縮率は測定で評価し、証明しないのが普通である。たとえば Lean 4 の検証済み DEFLATE 実装
lean-zip [2] は動的計画法による最適パーサを持つが、その証明ファイルには
"What is *not* proven ... optimality of the parse." と明記されている。

本稿の貢献は次のとおり。

1. 固定ハフマンの DEFLATE について、動的計画法の出力が仕様を満たすこと(健全性)と、
   仕様を満たすどの固定ハフマンのビット列よりも長くないこと(最短性)の機械検証(4 節)。
2. 符号長の表を任意に 1 組固定した場合への拡張(5 節)。符号を持たない記号がある表、
   遠い距離の方が安い表も扱う。
3. DEFLATE の長さの符号は、ビット最適 LZ77 の理論 [3] が仮定する「大きい整数ほど符号が長い」
   という性質を満たさないという指摘(6 節)。

主張しないこと: 新しいアルゴリズム、実用的な速度、DEFLATE 全体(動的ハフマンの表の選択、
無圧縮ブロック、ブロック分割を含む)の最短性。

## 2. 背景

DEFLATE のブロックの中身は、記号の列である。1 記号は次のどちらかになる。

- **リテラル**: 1 バイトをそのまま書く。
- **参照**: 長さ 3〜258 と距離 1〜32768 の組。距離だけ前の位置から、長さだけ写す。写し元と
  写し先は重なってよい。

長さと距離は、それぞれ「符号語で表す基準値」と「追加ビット」に分けて書く。固定ハフマンの
ブロックでは符号が仕様で決まっていて、1 記号のビット数は次のようになる。

- リテラル: 8 または 9 ビット
- 参照: (長さの符号 7 または 8 ビット + 追加 0〜5 ビット) + (距離の符号 5 ビット + 追加 0〜13 ビット)

長く写せる所を先に取る貪欲法は、最短とは限らない。`abcXbcdefghYabcdefgh` の末尾 8 バイト
`abcdefgh` は、次の 2 通りに書ける。

| 区切り方 | ビット数 |
|---|---|
| 参照 `abc` + 参照 `defgh` | 14 + 14 = 28 |
| リテラル `a` + 参照 `bcdefgh` | 8 + 14 = 22 |

## 3. 仕様

仕様 `Hlang/DeflateSpec.lean` は、RFC 1951 [1] を帰納的な関係として手で書き写したものである。
圧縮器の実装は読み込まず、ブロックの分け方、種類、一致の選び方を限定しない。
ビット列は `List Bool` で、展開済みの出力は直近が先頭のリストで持つ。

- `Body lit dist bits out out'`: 符号長の表が `lit`, `dist` のとき、ビット列 `bits`(終端記号まで)は、
  出力を `out` から `out'` に進める。
- `Blocks pos bits out out'`: ブロックの列全体。

固定ハフマンのブロックだけでできる列は、次の関係で定義する(`Num n v b` は、`b` が値 `v` の
`n` ビット表現であること)。

```lean
inductive FixedBlocks : List Bool → List UInt8 → List UInt8 → Prop
  | final {f t b out0 out} :
      Num 1 1 f → Num 2 1 t → Body fixedLit fixedDist b out0 out → FixedBlocks (f ++ t ++ b) out0 out
  | more {f t b rest out0 out1 out} :
      Num 1 0 f → Num 2 1 t → Body fixedLit fixedDist b out0 out1 → FixedBlocks rest out1 out →
      FixedBlocks (f ++ t ++ b ++ rest) out0 out
```

`FixedBlocks` の列が仕様の `Blocks` でもあることは、定理 `fixed_blocks` で示している。

## 4. 固定ハフマンでの最短

### 4.1 アルゴリズム

入力を `d`、長さを `n` とする。位置 `0..n` を頂点、リテラルと参照を辺とする有向非巡回グラフを
考え、辺の重みをその記号のビット数とする。後ろの位置から順に、終端までの最小値 `opt(i)` を求める。

```
opt(n) = 0
opt(i) = min( lit(d[i]) + opt(i+1),
              min over (len, dist) の候補: lenCost(len) + distCost(dist) + opt(i+len) )
```

候補はすべての長さを残し、各長さについては**最も近い距離だけ**を残す。固定ハフマンでは
`distCost` が距離について単調非減少なので(`distCost_mono`)、遠い距離を捨てても最小値は変わらない。
候補は距離 1 から順に調べ、それまでより長く一致したときに、増えた分の長さを追加して作る
(`cands`)。定理 `cands_spec` は、候補がすべて正しい参照であることと、どの正しい参照
`(len, dist)` にも、同じ長さで距離が `dist` 以下の候補があることを示す。

出力 `optimalBits d` は、この最小値を与える道を書いた、最後のブロック 1 個である。

### 4.2 定理

```lean
theorem optimal_correct (d : Array UInt8) :
    FixedBlocks (optimalBits d) [] d.toList.reverse ∧ (optimalBits d).length = opt d 0 + 10

theorem optimal_minimal (d : Array UInt8) (bits : List Bool)
    (h : FixedBlocks bits [] d.toList.reverse) : (optimalBits d).length ≤ bits.length
```

`+ 10` は、ブロックの見出し 3 ビットと終端記号 7 ビットである。

### 4.3 証明の構成

最短性の要点は、下界の証明を**仕様の導出に関する帰納法**にしたことである。比較相手の
ビット列がどの圧縮器で作られたかは仮定しない。`Body` の任意の導出について、次を示す
(`body_lower`)。

```
opt(|out|) + 7 ≤ |bits| + opt(|out'|)
```

`opt` はポテンシャル関数として働く。

- **終端記号**: 7 ビットで、位置は進まない。
- **リテラル**: 仕様の出力に現れるバイトは `d` のそのバイトなので、`opt(i) ≤ lit + opt(i+1)` が使える。
- **参照**: 仕様の `Copy` 関係と、最終出力が `d` であることから、`d` の中の一致が得られる
  (`same_of_copy`)。したがってこの参照はグラフの辺であり、`opt(i) ≤ cost + opt(i+len)` が使える
  (`opt_copy`)。

ブロックをまたぐ場合は、見出しのビット数だけ余りが出る(`blocks_lower`)。上界は、表をたどって
書いた列が `Body` の導出を持ち、長さがちょうど `opt(i) + 7` になることで示す(`parse_body`)。

仕様は実装より広い書き方を許すので、下界の側でそれを処理する必要がある。たとえば長さ 258 は、
記号 285(追加 0 ビット)のほかに、記号 284 と追加ビットの値 31 でも書ける。固定ハフマンでは
後者が長いことを、有限個の場合の確認(`len_read`)で示している。

## 5. 任意の符号表を固定した場合

`Hlang/OptimalTable.lean` は、固定の表を、任意の有効な符号長の表 `lit`, `dst`(`ValidLengths`:
長さ 15 以下で、符号が足りる)に一般化する。固定ハフマンとの違いは 3 つある。

1. 符号を持たない記号は使えないので、データを表せない表もある。結果は `Option` になる。
2. 近い距離が安いとは限らないので、**すべての距離**を比べる。
3. 長さの記号が 2 通りになる長さ 258 のために、すべての記号を比べる。

```lean
theorem bestBody_correct {lit dst} (vl : ValidLengths lit) (vd : ValidLengths dst)
    (d : Array UInt8) (bits : List Bool) (h : bestBody lit dst d = some bits) :
    Body lit dst bits [] d.toList.reverse

theorem bestBody_minimal {lit dst} (vl : ValidLengths lit) (vd : ValidLengths dst)
    (d : Array UInt8) (bits : List Bool) (h : Body lit dst bits [] d.toList.reverse) :
    ∃ b, bestBody lit dst d = some b ∧ b.length ≤ bits.length
```

2 つ目の定理は、完全性(同じ表で表せるなら必ず `some` を返す)と最短性を同時に述べている。

**動的ハフマンのブロック 1 個への系**。動的ハフマンのブロックは、表を書く部分と中身に分けられる
(`dynBlock_split`)。表を書く部分を変えずに中身を `bestBody` の結果に置き換えると、仕様を満たした
まま長くならない(`dynBlock_best`)。これは、表の選び方や表の書き方の最適化については何も言わない。

## 6. ビット最適 LZ77 の理論との関係

Ferragina, Nitto, Venturini [3] は、距離と長さを可変長の整数符号で書く LZ77 について、
ビット最適な区切りを効率よく求める方法を与えた。彼らは符号が **increasing cost property**
(x ≤ y と |f(x)| ≤ |f(y)| が同値)を持つと仮定し、この下で、符号の長さが変わる境目の辺だけを
残しても最短経路が保たれることを示している。

DEFLATE の固定ハフマンでは、長さの費用はこの性質を持たない。

| 長さ | 記号 | 符号 + 追加ビット |
|---|---|---|
| 227〜257 | 284 | 8 + 5 = 13 |
| 258 | 285 | 8 + 0 = 8 |

長さ 258 は、より短い長さより 5 ビット安い。そのため、長さについての枝刈りをそのまま DEFLATE に
適用するには、この例外を別に扱う必要がある。本稿の実装は長さを枝刈りせず、距離についてだけ
単調性を使うので、この問題の影響を受けない。任意の符号表(5 節)では距離の単調性も成り立たない。

これは仕様を読めば分かる事実で、実装者には知られていると考えられる。新しい定理としては主張しない。

## 7. 評価

### 7.1 出力の大きさ

`optimalBits` の出力と、zlib の固定ハフマン指定(level 9, `Z_FIXED`, raw DEFLATE)を比べた。
単位はバイト。`optimalBits` の出力は、すべて zlib で展開して入力と一致することを確認した。

| 入力 | 元の大きさ | 本稿(固定・最短) | 同リポジトリの `compressFixed` | zlib `Z_FIXED` | (参考)zlib 動的 |
|---|---:|---:|---:|---:|---:|
| 2 節の例 | 20 | 16 | 17 | 16 | 16 |
| `README.md` | 4,928 | 2,699 | 2,798 | 2,724 | 2,402 |
| `Hlang/Optimal.lean` | 31,690 | 9,695 | 10,395 | 9,991 | 8,908 |
| JPEG 画像 `test/chomado.jpg` | 26,943 | 27,844 | 27,940 | 27,924 | 25,707 |
| 一様な乱数 | 10,000 | 10,542 | 10,542 | 10,005 | 10,005 |
| 同じ文字の繰り返し | 10,000 | 67 | 67 | 68 | 28 |

`compressFixed` の値は、zlib の枠(6 バイト)を除いた大きさである。zlib は 1.2.12。
2 節の例では、`bestBody` に固定ハフマンの表を与えた結果も、同じ 128 ビット(見出しを含む)になった。
乱数は Python の `random.seed(1)` で作った。

`Z_FIXED` は、zlib が無圧縮ブロックの方が短いと判断すると無圧縮を使うので、固定ハフマンどうしの
比較にならない入力がある。最短性の定理の範囲は固定ハフマンだけである。

### 7.2 計算量

窓の大きさを W = 32768、一致の最大長を L = 258 とすると、固定ハフマン版の手間は最悪
O(n · min(n, W) · L) である(解析であり、証明はしていない)。W と L は定数だが大きく、n が W より
小さい範囲では n の 2 乗で増える。大きなデータを想定した実装ではない。
7.1 節の測定は、コンパイルせずに `lean --run` で実行し、約 3 万バイトの入力 1 つに 7〜9 分かかった
(macOS arm64、1 回)。これはコンパイルした場合の速度ではない。

### 7.3 証明の規模

| ファイル | 行数 | 中身 |
|---|---|---|
| `Hlang/DeflateSpec.lean` | 169 | 仕様 |
| `Hlang/Optimal.lean` | 708 | 固定ハフマン |
| `Hlang/OptimalTable.lean` | 456 | 任意の表 |

ほかに、`DeflateSpecProofs.lean` などの補題を使う。

## 8. 信頼の前提と限界

- **仕様の正しさ**: `DeflateSpec` は RFC 1951 を手で書き写したもので、RFC との一致は機械では
  確かめられない。下界の定理の意味は、この仕様に依存する。
- **公理**: `sorry` はない。`propext`、`Classical.choice`、`Quot.sound` のほかに、有限個の場合の
  確認に使った `native_decide` 由来の公理がある。したがって Lean のコンパイラも信頼している。
- **範囲**: 固定ハフマンだけの結果は、無圧縮や動的ハフマンを使う出力より長いことがある。
- **枠**: 対象はビット列である。バイトへの詰め込み、zlib や gzip の枠は定理に含まれない。
- **実装との関係**: `optimalBits` は、同じリポジトリの圧縮器 `Zlib.compress` には組み込んでいない。

**DEFLATE 全体の最短について(未証明)**。記号の数と符号長の上限が定数なので、符号表の候補は
有限個である。ブロックの境目、ビット位置の 8 の余り(無圧縮ブロックの位置合わせ)を状態に持つ
動的計画法を考えれば、厳密な最短は理論上は多項式時間で求まると考えられる。ただし候補の表の数が
天文学的で、実行できない。これは証明していないし、本稿の貢献にも数えない。

## 9. 関連研究

2026-12-17 に Web で調べた。網羅的な調査ではない。

**ビット最適な区切り(紙の証明)**。[3] は、ビット最適な区切りを最短経路問題として扱う定式化を
Schuegraf と Heaps [4] に従うものとしている。Katajainen と Raita [5] は、固定した辞書で符号化する
問題を最短経路問題とし、入力の長さに比例する作業領域があれば最適な符号化が得られるとしている。
語数を最小にする問題では、接尾辞について閉じた静的な辞書に対して貪欲法が最適であることを
Cohn と Khazan [6] が、上限のある LZ77 の辞書に対して最適であることを Crochemore ら [7] が
示している。ビット数では貪欲法は最適でない。[3] は貪欲法が最適より Ω(log n / log log n) 倍
長くなる文字列の族を示し、
Kosolobov [8] はこの種の上界と下界を詰めた。Farruggia ら [9] は、展開時間の制約を加えた
2 目的の最適化を扱う。これらは紙の上の証明である。
なお、[4] は本文も要旨も入手できず、[5] と [6] は要旨だけを確認した。

**実用の圧縮器**。Zopfli [10] は、費用の見積もりを繰り返し更新しながら最短経路で区切る
DEFLATE 圧縮器である。出力の最短性を形式的に保証するものではない。

**検証済みの圧縮**。

| 研究 | 証明器 | 往復 | 仕様への適合 | 出力長の最小性 |
|---|---|---|---|---|
| Senjak と Hofmann [11] | Coq | あり | あり | 扱っていない |
| lean-zip [2] | Lean 4 | あり | あり | 証明しないと明記 |
| 本稿 | Lean 4 | 固定ハフマン版は適合を証明(※) | あり | あり(固定ハフマン、固定の表) |

※ `optimal_correct` は、出力が仕様上そのデータを表すことを述べる。実行可能な展開器との往復は、
この定理には含まれない。

[11] の圧縮器は固定ハフマンのブロックを使い、後方参照を探すもので、最適な符号はまだ使わないと
述べている。圧縮率の最適性は主張していない。

**符号の最適性の機械検証**。ハフマン符号の最適性は、Coq では Théry [12]、Isabelle/HOL では
Blanchette [13] が証明している。これは記号の頻度が与えられたときの符号の最適性である。本稿は
逆に、符号が与えられたときの区切りの最適性を扱う。両方を組み合わせても、区切りと符号は互いに
依存するので、そのままでは DEFLATE 全体の最短性にはならない。

## 10. まとめ

DEFLATE の固定ハフマンと固定の符号表について、最短経路で求めた区切りが、仕様を満たすどの
ビット列よりも長くないことを Lean 4 で証明した。今後の課題は、(1) 長さ制限付きハフマン符号の
最適性の証明と組み合わせて、与えられた記号列に対する動的ハフマンの表まで最適にすること、
(2) 無圧縮ブロックを含むブロック分割の最適性、(3) 実行可能な速度にすること、である。

## 参考文献

1. P. Deutsch. DEFLATE Compressed Data Format Specification version 1.3. RFC 1951, 1996.
   <https://www.rfc-editor.org/rfc/rfc1951>
2. K. Morrison ほか. lean-zip. <https://github.com/kim-em/lean-zip>
   (引用は `Zip/Spec/LZ77OptimalCorrect.lean`、2026-12-17 閲覧)
3. P. Ferragina, I. Nitto, R. Venturini. On the bit-complexity of Lempel-Ziv compression.
   SIAM J. Comput. 42(4):1521–1541, 2013. プレプリント: <https://arxiv.org/abs/0802.0835>
4. E. J. Schuegraf, H. S. Heaps. A comparison of algorithms for data base compression by use of
   fragments as language elements. Inf. Storage Retr. 10(9–10):309–319, 1974.
   <https://doi.org/10.1016/0020-0271(74)90069-2>
5. J. Katajainen, T. Raita. An approximation algorithm for space-optimal encoding of a text.
   Comput. J. 32(3):228–237, 1989. <https://doi.org/10.1093/comjnl/32.3.228>
6. M. Cohn, R. Khazan. Parsing with suffix and prefix dictionaries. DCC 1996, 180–189.
   <https://doi.org/10.1109/DCC.1996.488323>
7. M. Crochemore, A. Langiu, F. Mignosi. Note on the greedy parsing optimality for
   dictionary-based text compression. <https://arxiv.org/abs/1211.5350>
8. D. Kosolobov. Relations between greedy and bit-optimal LZ77 encodings. STACS 2018,
   LIPIcs 96, 46:1–46:14. <https://doi.org/10.4230/LIPIcs.STACS.2018.46>
9. A. Farruggia, P. Ferragina, A. Frangioni, R. Venturini. Bicriteria data compression.
   SIAM J. Comput. 48(5):1603–1642, 2019. <https://arxiv.org/abs/1307.3872>
10. Google. Zopfli Compression Algorithm. <https://github.com/google/zopfli>
11. C.-S. Senjak, M. Hofmann. An implementation of Deflate in Coq. FM 2016, LNCS 9995, 612–627.
    <https://arxiv.org/abs/1609.01220>
12. L. Théry. Formalising Huffman's algorithm. Technical Report TRCS 034/2004, University of L'Aquila,
    2004. <https://hal.science/hal-02149909>
13. J. C. Blanchette. Proof pearl: Mechanizing the textbook proof of Huffman's algorithm.
    J. Autom. Reason. 43(1):1–18, 2009. <https://doi.org/10.1007/s10817-009-9116-y>
    (内容は同じ著者の Archive of Formal Proofs の文書で確認した:
    <https://isa-afp.org/entries/Huffman.html>)

## 付録: 再現方法

Lean 4.36.0。

```sh
lake build Hlang
```

公理は、`import Hlang.OptimalTable` したファイルで `#print axioms Hlang.Optimal.optimal_minimal` などを
実行すると確認できる。

7.1 節の測定は、次の Lean プログラムをリポジトリ直下に `Eval.lean` として置き、
`lake env lean --run Eval.lean 入力…` で実行する。出力は `入力.opt` に書く。

```lean
import Hlang.Optimal
open Hlang

def pack (bits : List Bool) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  let mut acc : Nat := 0
  let mut n := 0
  for b in bits do
    acc := acc + (b.toNat <<< n)
    n := n + 1
    if n == 8 then
      out := out.push acc.toUInt8
      acc := 0
      n := 0
  if n > 0 then out := out.push acc.toUInt8
  return out

def main (args : List String) : IO Unit := do
  for f in args do
    let data ← IO.FS.readBinFile f
    IO.FS.writeBinFile (f ++ ".opt") (pack (Optimal.optimalBits data.data))
```

展開の確認と zlib の測定は、Python の `zlib` で行う。

```python
import sys, zlib
for f in sys.argv[1:]:
    d, o = open(f, 'rb').read(), open(f + '.opt', 'rb').read()
    assert zlib.decompress(o, -15) == d
    def size(strategy):
        c = zlib.compressobj(9, zlib.DEFLATED, -15, 9, strategy)
        return len(c.compress(d) + c.flush())
    print(f, len(d), len(o), size(zlib.Z_FIXED), size(zlib.Z_DEFAULT_STRATEGY))
```
