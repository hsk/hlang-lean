# DEFLATE の LZ77 区切りの最短性を Lean 4 で機械検証する

Hiroshi Sakurai(草稿、2026-12-17)

## 要旨

LZ77 圧縮では、同じデータを表す区切り方が何通りもあり、どれを選ぶかで出力のビット数が変わる。
ビット数を最小にする区切りを最短経路問題として求める方法は、古くから知られている。本稿では、
DEFLATE(RFC 1951)についてこの方法を Lean 4 で実装し、結果が最短であることを証明した。
比較の相手は、自分で決めた区切りのモデルではない。圧縮器とは独立に書いた DEFLATE の仕様を
満たす**すべてのビット列**である。証明したのは次の 2 つである。
(1) 固定ハフマンのブロックだけを使う範囲では、複数ブロックに分けるものも含めて、出力は最短である。
(2) 符号表を 1 組固定すると、その表で書いたブロックの中身として最短のものを返す。表せる中身が
あれば必ず見つける。
さらに、ビット最適 LZ77 の理論で使われる辺の枝刈りが、DEFLATE ではそのまま成り立たないことを、
17 バイトの反例で示す。
調べた範囲では、LZ77 系の圧縮器の出力長の最小性を定理証明器で示した先行例は見つからなかった。

## 1. はじめに

検証済みの圧縮器の研究は、主に**往復**(展開すると元に戻る)と**形式への適合**を対象にしてきた。
圧縮率は測定で評価し、証明しないのが普通である。たとえば Lean 4 の検証済み DEFLATE 実装
lean-zip [2] は、費用の見積もりに基づく動的計画法の区切りを持つが、その証明ファイルには
"What is *not* proven ... optimality of the parse." と明記されている。

往復の証明だけでは、圧縮器が短い出力を返すことは何も保証されない。圧縮しない圧縮器も往復は
満たすからである。最短性を定理にするには、「同じデータを表すほかのすべての出力」を形式的に
定める必要がある。本稿は、それを圧縮器の内部のモデルではなく、形式の仕様で定める。

本稿の貢献は次のとおり。

1. 固定ハフマンの DEFLATE について、動的計画法の出力が仕様を満たすこと(健全性)と、
   仕様を満たすどの固定ハフマンのビット列よりも長くないこと(最短性)の機械検証(4 節)。
2. 符号長の表を任意に 1 組固定した場合への拡張(5 節)。符号を持たない記号がある表や、
   遠い距離の方が安い表も扱う。
3. ビット最適 LZ77 の理論 [3] の枝刈りが、DEFLATE では最短経路を失うことの具体例(6 節)。
   原因は、長さ 258 の例外だけでなく、一致の最小の長さが 3 であることにもある。

次のことは主張しない。

- 新しいアルゴリズムや、実用的な速度
- DEFLATE 全体(動的ハフマンの表の選択、無圧縮ブロック、ブロック分割を含む)の最短性

## 2. 背景

DEFLATE のブロックの中身は、記号の列と終端記号である。1 記号は次のどちらかになる。

- **リテラル**: 1 バイトをそのまま書く。
- **参照**: 長さ 3〜258 と距離 1〜32768 の組。距離だけ前の位置から、長さだけ写す。写し元と
  写し先は重なってよい。

長さと距離は、それぞれ「符号語で表す基準値」と「追加ビット」に分けて書く。固定ハフマンの
ブロックでは符号が形式で決まっていて、1 記号のビット数は次のようになる。

- リテラル: 8 または 9 ビット
- 参照: (長さの符号 7 または 8 ビット + 追加 0〜5 ビット) + (距離の符号 5 ビット + 追加 0〜13 ビット)

長く写せる所を先に取る貪欲法は、最短とは限らない。`abcXbcdefghYabcdefgh`(20 バイト)の末尾
8 バイト `abcdefgh` は、次の 2 通りに書ける。貪欲法は上の行になる。

| 区切り方 | ビット数 |
|---|---|
| 参照 `abc`(距離 12)+ 参照 `defgh`(距離 9) | 14 + 14 = 28 |
| リテラル `a` + 参照 `bcdefgh`(距離 9) | 8 + 14 = 22 |

## 3. 仕様

仕様 `Hlang/DeflateSpec.lean` は、RFC 1951 [1] を帰納的な関係として手で書いたものである
(Prolog で書いた規則を Lean に写した)。圧縮器の実装は読み込まず、ブロックの分け方、種類、
一致の選び方を限定しない。ビット列は `List Bool` で、展開済みの出力は直近が先頭のリストで持つ。

- `Body lit dist bits out out'`: 符号長の表が `lit`, `dist` のとき、ビット列 `bits`(終端記号まで)は、
  出力を `out` から `out'` に進める。
- `Blocks pos bits out out'`: ビット位置 `pos` から始まるブロックの列全体。

固定ハフマンのブロックだけでできる列は、次の関係で定義する(`Num n v b` は、`b` が値 `v` の
`n` ビット表現であること)。1 ビット目が「最後のブロックか」、次の 2 ビットがブロックの種類である。

```lean
inductive FixedBlocks : List Bool → List UInt8 → List UInt8 → Prop
  | final {f t b out0 out} :
      Num 1 1 f → Num 2 1 t → Body fixedLit fixedDist b out0 out → FixedBlocks (f ++ t ++ b) out0 out
  | more {f t b rest out0 out1 out} :
      Num 1 0 f → Num 2 1 t → Body fixedLit fixedDist b out0 out1 → FixedBlocks rest out1 out →
      FixedBlocks (f ++ t ++ b ++ rest) out0 out
```

`FixedBlocks` の列が仕様の `Blocks` でもあることは、定理 `fixed_blocks` で示した。この定理は、
固定の表が有効であること(`ValidLengths`)を仮定に取り、その仮定は別の補題で証明してある。

**仕様と RFC の差**。この仕様は、RFC の表より 1 か所だけ広い。RFC の表では、記号 284 は長さ
227〜257 を表す。仕様は追加ビットの値 0〜31 をすべて許すので、記号 284 と値 31 で長さ 258 も書ける。
Senjak と Hofmann [11] は、この書き方を規格違反として扱っている。一方、zlib 1.2.12 はこれを
258 として展開した。この差は、定理に次のように影響する。

- 固定ハフマン(4 節)では影響しない。`optimalBits` は 258 を常に記号 285 で書く。下界は、RFC より
  広い集合について成り立つので、RFC どおりの列についても成り立つ。
- 任意の表(5 節)では、下界は同じ理由で成り立つ。しかし、記号 285 に符号がないか高い表では、
  `bestBody` の出力がこの書き方を含むことがある。その出力は、RFC を厳密に読むと適合しない。

## 4. 固定ハフマンでの最短

### 4.1 アルゴリズム

入力を `d`、長さを `n` とする。位置 `0..n` を頂点、リテラルと参照を辺とする有向非巡回グラフを
考え、辺の重みをその記号のビット数とする。後ろの位置から順に、終端までの最小値 `opt(i)` を求める。

```
opt(n) = 0
opt(i) = min( lit(d[i]) + opt(i+1),
              min over (len, dist) の候補: lenCost(len) + distCost(dist) + opt(i+len) )
```

候補は、書けるすべての長さを残し、各長さについては**最も近い距離だけ**を残す。固定ハフマンでは
`distCost` が距離について単調非減少なので(`distCost_mono`)、遠い距離を捨てても最小値は変わらない。
候補は距離 1 から順に調べ、それまでより長く一致したときに、増えた分の長さを追加して作る
(`cands`)。定理 `cands_spec` は、次の 2 つを示す。

- 候補はすべて正しい参照である。
- どの正しい参照 `(len, dist)` にも、同じ長さで距離が `dist` 以下の候補がある。

出力 `optimalBits d` は、この最小値を与える道を書いた、最後のブロック 1 個である。

### 4.2 定理

```lean
theorem optimal_correct (d : Array UInt8) :
    FixedBlocks (optimalBits d) [] d.toList.reverse ∧ (optimalBits d).length = opt d 0 + 10

theorem optimal_minimal (d : Array UInt8) (bits : List Bool)
    (h : FixedBlocks bits [] d.toList.reverse) : (optimalBits d).length ≤ bits.length
```

`+ 10` は、ブロックの見出し 3 ビットと終端記号 7 ビットである。入力の長さに制限はなく、空の
入力も含む。`optimal_correct` と `fixed_blocks` から、出力が仕様の `Blocks` を満たすことも
従う(付録 A)。

### 4.3 証明の構成

最短性の要点は、下界を**仕様の導出に関する帰納法**で示すことである。比較相手のビット列が
どう作られたかは仮定しない。中心になるのは次の補題である(`body_lower`)。

> `Body fixedLit fixedDist bits out out'` が成り立ち、`out'` が `d` の先頭部分(を逆順にしたもの)
> ならば、`opt(|out|) + 7 ≤ |bits| + opt(|out'|)`。

`opt` はポテンシャル関数として働く。`out` が空で `out'` が `d` 全体なら、`opt(n) = 0` なので、
`opt(0) + 7 ≤ |bits|` となる。帰納法の各場合は次のとおり。

- **終端記号**: 7 ビットで、位置は進まない。
- **リテラル**: 仕様の出力に現れるバイトは `d` のそのバイトなので、`opt(i) ≤ lit + opt(i+1)` が使える。
- **参照**: 仕様の `Copy` 関係と、最終出力が `d` の先頭部分であることから、`d` の中の一致が得られる
  (`same_of_copy`)。したがってこの参照はグラフの辺であり、`opt(i) ≤ cost + opt(i+len)` が使える
  (`opt_copy`)。写し元と写し先が重なる場合も、ここで一緒に扱う。

複数ブロックの場合は、ブロックごとに見出しと終端記号の 10 ビットが加わる(`blocks_lower`)。
固定ハフマンではどのブロックも同じ符号を使うので、分けても得にならない。

上界は、表をたどって書いた列が `Body` の導出を持ち、長さがちょうど `opt(i) + 7` になることで示す
(`parse_body`)。

下界の側では、仕様が許す書き方をすべて処理する必要がある。3 節で述べた長さ 258 の 2 通りの
書き方がその例である。固定ハフマンでは、記号 285 が 8 ビット、記号 284 と値 31 が 13 ビットなので、
後者を使っても短くならない。これは有限個の場合の確認(`len_read`)で示した。

## 5. 任意の符号表を固定した場合

`Hlang/OptimalTable.lean` は、固定の表を、任意の有効な符号長の表 `lit`, `dst` に一般化する。
有効(`ValidLengths`)とは、長さが 15 以下で、どの長さでも符号が足りることである。
固定ハフマンとの違いは 3 つある。

1. 符号を持たない記号は使えないので、データを表せない表もある。結果は `Option` になる。
2. 近い距離が安いとは限らないので、**すべての距離**を比べる。
3. 長さ 258 は 2 通りに書けて、どちらが短いかは表による。そこで、すべての長さの記号を比べる。

```lean
theorem bestBody_correct {lit dst : List Nat} (vl : ValidLengths lit) (vd : ValidLengths dst)
    (d : Array UInt8) (bits : List Bool) (h : bestBody lit dst d = some bits) :
    Body lit dst bits [] d.toList.reverse

theorem bestBody_minimal {lit dst : List Nat} (vl : ValidLengths lit) (vd : ValidLengths dst)
    (d : Array UInt8) (bits : List Bool) (h : Body lit dst bits [] d.toList.reverse) :
    ∃ b, bestBody lit dst d = some b ∧ b.length ≤ bits.length
```

2 つ目の定理は、完全性(同じ表で表せるなら必ず `some` を返す)と最短性を同時に述べている。

**動的ハフマンのブロック 1 個への系**。データ全体を、最後の動的ハフマンのブロック 1 個で書く場合を
考える。このブロックは、表を書く部分と中身に分けられる(`dynBlock_split`)。表を書く部分を変えずに
中身を `bestBody` の結果に置き換えると、仕様を満たしたまま長くならない(`dynBlock_best`)。
表の選び方や表の書き方の最適化については、何も言わない。前のブロックの出力を参照する、途中の
ブロックも対象外である。

## 6. ビット最適 LZ77 の理論との関係

Ferragina, Nitto, Venturini [3] は、距離と長さを可変長の整数符号で書く LZ77 について、
ビット最適な区切りを効率よく求める方法を与えた。彼らは符号が **increasing cost property**
(x ≤ y と |f(x)| ≤ |f(y)| が同値)を持つと仮定する。この節では、これを「大きい整数ほど符号が
短くならない」という単調性として読む。この下で、各頂点から出る辺のうち**極大**なもの、つまり
1 つ長い辺にすると距離か長さの符号が長くなるものだけを残しても、最短経路が保たれる。

この議論は、先の位置ほど残りの費用が増えないこと、つまり `opt(i) ≥ opt(i+1)` に支えられている。
直観的には、`i` からの道の先頭を 1 文字削れば、`i+1` からの同じかより安い道になる。
DEFLATE の固定ハフマンでは、2 つの理由でこれが成り立たない。

**理由 1: 長さ 258 の例外**。長さの費用(符号 + 追加ビット)は単調ではない。

| 長さ | 記号 | 符号 + 追加ビット |
|---|---|---|
| 131〜257 | 281〜284 | 8 + 5 = 13 |
| 258 | 285 | 8 + 0 = 8 |

`a` を 259 個並べた入力では、`opt(1) = 13`(長さ 258 の参照)、`opt(2) = 18`(長さ 257 の参照)で、
1 文字少ない方が 5 ビット高い。

**理由 2: 最小の長さ 3**。[3] のグラフでは、2 文字の参照も辺になる。DEFLATE では、長さ 3 の参照を
1 文字削ると、参照として書けない。`abcXabc` では、`opt(4) = 12`(参照 `abc`)、`opt(5) = 16`
(リテラル 2 個)である。

理由 2 だけでも、枝刈りは最短経路を失う。入力 `efgXabcdeYabcdefg`(17 バイト)の末尾 7 バイト
`abcdefg` を考える。

| 区切り方 | ビット数 |
|---|---|
| 参照 `abcde`(距離 6)+ リテラル `f`, `g` | 13 + 16 = 29 |
| 参照 `abcd`(距離 6)+ 参照 `efg`(距離 14) | 13 + 14 = 27 |

`abcd` と `abcde` は同じ 13 ビットなので、`abcd` の辺は極大ではなく、枝刈りで消える。最短の
27 ビットには、この辺が必要である。入力全体では、枝刈りなしの最小値が `opt(0) = 107`、極大な
参照だけを残した最小値が 109 になる。

これは [3] の誤りではない。DEFLATE が [3] の仮定の外にあるということである。[3] の枝刈りを
DEFLATE に使うには、この 2 つの例外を別に扱う必要がある。本稿のアルゴリズムは長さを枝刈りせず、
距離についてだけ単調性を使うので、影響を受けない。任意の符号表(5 節)では、距離の単調性も
成り立たない。

この節の数値は、Lean の `opt` と、別に書いた Python のプログラムで計算した。定理としては
形式化していない。どちらの例外も仕様を読めば分かることなので、実装者には知られている可能性がある。

## 7. 評価

### 7.1 出力の大きさ

`optimalBits` の出力と、zlib 1.2.12 の出力(level 9, memLevel 9, raw DEFLATE)を比べた。単位は
バイト。`optimalBits` の出力は、すべて zlib で展開して入力と一致することを確認した。

| 入力 | 元の大きさ | 本稿(固定・最短) | `compressFixed` | zlib `Z_FIXED` | (参考)zlib 既定 |
|---|---:|---:|---:|---:|---:|
| 2 節の例 | 20 | 16 | 17 | 16 | 16(固定) |
| `README.md` | 4,928 | 2,699 | 2,798 | 2,724 | 2,402(動的) |
| `Hlang/Optimal.lean` | 31,690 | 9,695 | 10,395 | 9,991 | 8,908(動的) |
| JPEG 画像 `test/chomado.jpg` | 26,943 | 27,844 | 27,940 | 27,924 | 25,707(動的) |
| 一様な乱数 | 10,000 | 10,542 | 10,542 | 10,005(無圧縮) | 10,005(無圧縮) |
| 同じ文字の繰り返し | 10,000 | 67 | 67 | 68 | 28(動的) |

- 入力は、コミット `ea9529d` の時点のファイルである。乱数と繰り返しの作り方は付録 B に示す。
- `compressFixed` は、同じリポジトリにある、最短を求めない固定ハフマンの圧縮器である。zlib の枠
  (6 バイト)を除いた大きさを示す。
- かっこの中は、zlib が実際に選んだブロックの種類である。`Z_FIXED` の列は、乱数のほかは
  すべて固定ハフマンのブロック 1 個だった。乱数では無圧縮を選ぶので、固定ハフマンどうしの比較に
  ならない。

固定ハフマンどうしで比べると、zlib との差は 0〜3.0% だった。`README.md` で 0.9%、
`Hlang/Optimal.lean` で 3.0% である。逆に、動的ハフマンを使う zlib 既定と比べると、この 2 つの
ファイルと JPEG 画像で、本稿の出力は 8〜12% 大きい。「最短」は固定ハフマンの範囲に限った
性質であり、実用上の圧縮率の高さを意味しない。

### 7.2 実装の突き合わせ

定理とは独立な確認として、固定ハフマンの最小値を、すべての長さと最短の距離を総当たりする Python の
プログラムでも計算した。無作為に作った 300 個の入力(700 バイト未満)で、`optimalBits` の長さは
すべて一致した。同じ入力のうち 84 個で、6 節の枝刈りをした場合の最小値は本当の最小値より大きかった。
84 個という割合は入力の作り方によるもので、実際のデータでの頻度を示すものではない。

また、2 節の例では、`bestBody` に固定ハフマンの表を与えた結果も、`optimalBits` と同じ 128 ビット
(見出し 3 ビットを含む)になった。

### 7.3 計算量

窓の大きさを W = 32768、一致の最大長を L = 258、入力の長さを n とする。固定ハフマン版の手間は最悪
O(n · min(n, W) · L) である。各位置で、最大 min(n, W) 通りの距離について、最大 L バイトを比べる。
任意の表の版は、すべての距離と長さの組を比べ、そのたびに表のリストを最大 L 個たどるので、最悪
O(n · min(n, W) · L²) である。どちらも解析であり、証明はしていない。W と L は定数だが大きく、n が
W より小さい範囲では n の 2 乗で増える。

コンパイルした実行ファイルで固定ハフマン版を 1 回ずつ測ると、`Hlang/Optimal.lean` に 20 秒、
JPEG 画像に 14 秒、`README.md` に 0.5 秒かかった(Apple M3、macOS)。大きなデータを想定した実装では
ない。

### 7.4 証明の規模

| ファイル | 行数 | 中身 |
|---|---:|---|
| `Hlang/DeflateSpec.lean` | 169 | 仕様 |
| `Hlang/Optimal.lean` | 708 | 固定ハフマン |
| `Hlang/OptimalTable.lean` | 456 | 任意の表 |

行数は、空行と注釈を含む。ほかに、`DeflateSpecProofs.lean` などの補題を使う。

## 8. 信頼の前提と限界

- **仕様の正しさ**: `DeflateSpec` は手で書いたもので、RFC との一致は機械では確かめられない。
  定理の意味は、この仕様に依存する。分かっている差は 3 節に書いた。
- **「固定ハフマンだけ」の定義**: 最短性の定理が比べる範囲は `FixedBlocks` で決まる。仕様の `Blocks` の
  うち、すべてのブロックが固定ハフマンであるものが `FixedBlocks` に含まれることは、定義を見れば
  分かるが、定理としては書いていない。
- **公理**: `sorry` はない。4 節と 5 節の主な定理は、`propext`、`Classical.choice`、`Quot.sound` の
  ほかに、`native_decide` 由来の公理に依存する。`native_decide` は、長さや距離の表についての有限個の
  場合の確認に使った。したがって、Lean のカーネルに加えてコンパイラも信頼している。
- **範囲**: 固定ハフマンだけの結果は、無圧縮や動的ハフマンを使う出力より長いことがある。
- **枠**: 対象はビット列である。バイトへの詰め込み、zlib や gzip の枠は定理に含まれない。
- **実装との関係**: `optimalBits` は、同じリポジトリの圧縮器 `Zlib.compress` には組み込んでいない。

**DEFLATE 全体の最短について(未証明)**。記号の数と符号長の上限が定数なので、符号表の候補は
有限個である。ブロックの境目と、ビット位置の 8 の余り(無圧縮ブロックの位置合わせに要る)を状態に
持つ動的計画法を考えれば、厳密な最短は理論上は多項式時間で求まると考えられる。ただし、候補の表の
数が天文学的なので、実行できない。これは見通しであり、本稿の貢献には数えない。

## 9. 関連研究

2026-12-17 に Web で調べた。網羅的な調査ではない。

**区切りの最適性(紙の証明)**。Schuegraf と Heaps [4] は、区切りの問題を最短経路問題として扱った。
[3] もこの定式化に従う。Katajainen と Raita [5] は、固定した辞書で符号化する問題を最短経路問題とし、
入力の長さに比例する作業領域があれば最適な符号化が得られるとしている。

語数を最小にする問題では、貪欲法が最適になる。接尾辞について閉じた静的な辞書では Cohn と
Khazan [6] が、上限のある LZ77 の辞書では Crochemore ら [7] が示した。ビット数では、貪欲法は最適で
ない。[3] は、貪欲法が最適より Ω(log n / log log n) 倍長くなる文字列の族を示した。Kosolobov [8] は、
アルファベットの大きさが定数の場合にこの比が O(log n / log log log n) であり、この上界が厳密で
あることを示した。Farruggia ら [9] は、展開時間の制約を加えた 2 目的の最適化を扱う。

本稿の数学的な内容は、最短経路による古典的な方法に含まれる。違いは、実際の形式の仕様に対して
機械検証したことにある。

**実用の圧縮器**。Zopfli [10] は、費用の見積もりを繰り返し更新しながら最短経路で区切る
DEFLATE 圧縮器である。出力の最短性を形式的に保証するものではない。

**検証済みの DEFLATE 圧縮**。

| 研究 | 道具 | 主に検証したこと | 出力長の最小性 |
|---|---|---|---|
| Senjak と Hofmann [11] | Coq | 仕様への適合と往復 | 扱っていない |
| lean-zip [2] | Lean 4 | 往復 | 証明しないと明記 |
| conjectures-deflate [14] | Lean 4 | 区切りの往復(符号化と枠は試験のみ) | 主張していない |
| verified-deflate [15] | Kani, Verus | 停止性、部品ごとの性質、大きさに上限のある往復など | 主張していない |
| 本稿 | Lean 4 | 仕様への適合(※) | 証明(固定ハフマン、固定した表) |

※ `optimal_correct` は、出力が仕様上そのデータを表すことを述べる。実行可能な展開器との往復は、
この定理には含まれない。

[11] の圧縮器は、後方参照を探して固定ハフマンのブロックで書くもので、最適なハフマン符号は
まだ使わないと述べている。[14] は、区切りの圧縮率を競う大会の提出物をもとにしている。圧縮率は
測定で比べ、証明するのは区切りの正しさである。

**符号の最適性の機械検証**。ハフマン符号の最適性は、Coq では Théry [12]、Isabelle/HOL では
Blanchette [13] が証明している。これは記号の頻度が与えられたときの符号の最適性である。本稿は
逆に、符号が与えられたときの区切りの最適性を扱う。区切りと符号は互いに依存するので、両方を
組み合わせても、そのままでは DEFLATE 全体の最短性にはならない。

## 10. まとめ

固定ハフマンの DEFLATE と、符号表を固定したブロックの中身について、最短経路で求めた区切りが、
仕様を満たすどのビット列よりも長くないことを Lean 4 で証明した。下界を仕様の導出に関する帰納法で
示したので、定理は特定の圧縮器のモデルに依存しない。また、DEFLATE の長さ 258 の例外と最小の長さ 3 が、
ビット最適 LZ77 の理論の枝刈りを妨げることを、具体例で示した。

今後の課題は次のとおり。

1. 長さ制限付きハフマン符号の最適性の証明と組み合わせて、与えられた記号列に対する動的ハフマンの
   表まで最適にすること
2. 無圧縮ブロックを含むブロック分割の最適性
3. 6 節の例外を扱う枝刈りを証明し、実行を速くすること
4. `native_decide` を使わない証明にして、信頼の前提を減らすこと

## 参考文献

Web の文献は、すべて 2026-12-17 に閲覧した。[4] は本文も要旨も入手できず、[3] と [7] の記述に
よる。[5]、[6]、[9] は要旨だけを、[3]、[7]、[8]、[11] はプレプリント版を確認した。

1. P. Deutsch. DEFLATE Compressed Data Format Specification version 1.3. RFC 1951, 1996.
   <https://www.rfc-editor.org/rfc/rfc1951>
2. K. Morrison ほか. lean-zip. <https://github.com/kim-em/lean-zip>
   (引用は `Zip/Spec/LZ77OptimalCorrect.lean`、コミット `7fed821`)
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
   dictionary-based text compression. Theor. Comput. Sci. 525:55–59, 2014.
   <https://doi.org/10.1016/j.tcs.2014.01.013> プレプリント: <https://arxiv.org/abs/1211.5350>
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
14. Conjectures.io. conjectures-deflate(Rust のパッケージ名は verified-deflate).
    <https://github.com/conjectures-io/conjectures-deflate>(コミット `712c9ce` の README)
15. Crunchy000. verified-deflate. <https://github.com/Crunchy000/verified-deflate>
    (コミット `d3442b2` の README。[14] とは別のもの)


## 付録 A: 証明の確認

Lean 4.36.0 を使う。リポジトリ直下で次を実行する。

```sh
lake build Hlang
```

次のファイルを `lake env lean` で検査すると、主な定理の公理を確認できる。`optimal_blocks` は、
出力が仕様の `Blocks` を満たすという 4.2 節の系である。この系は、リポジトリの Lean ファイルには
入っていない。

```lean
import Hlang.OptimalTable
import Hlang.DeflateSpecProofs
open Hlang.Optimal Hlang.DeflateSpec Hlang.Zlib

theorem optimal_blocks (d : Array UInt8) :
    Blocks 0 (optimalBits d) [] d.toList.reverse :=
  fixed_blocks (optimal_correct d).1
    (fixedLit_toList ▸ rfc_valid rfc_fixedLit) (fixedDist_toList ▸ rfc_valid rfc_fixedDist) 0

#print axioms optimal_blocks
#print axioms optimal_minimal
#print axioms bestBody_correct
#print axioms bestBody_minimal
#print axioms dynBlock_best

-- 6 節の数値
def b (s : String) : Array UInt8 := s.toUTF8.data
#eval opt (b "efgXabcdeYabcdefg") 0                                   -- 107
#eval (opt (b "abcXabc") 4, opt (b "abcXabc") 5)                      -- (12, 16)
#eval (opt (Array.replicate 259 97) 1, opt (Array.replicate 259 97) 2) -- (13, 18)
```

## 付録 B: 測定の再現

リポジトリとは別のディレクトリに、`lean-toolchain` の写しと、次の `lakefile.toml` と `Eval.lean` を置く。
`path` はリポジトリの場所に直す。`lake build ev` でコンパイルし、`.lake/build/bin/ev 入力…` で
実行する。出力は `入力.opt` に書く。

```toml
name = "eval"

[[require]]
name = "hlang"
path = "../hlang-lean"

[[lean_exe]]
name = "ev"
root = "Eval"
```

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

乱数と繰り返しの入力は、次の Python で作る。

```python
import random
random.seed(1)
open('random.bin', 'wb').write(bytes(random.randrange(256) for _ in range(10000)))
open('same.bin', 'wb').write(b'a' * 10000)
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

6 節の枝刈りと 7.2 節の突き合わせに使った最小値の計算は、次のとおり。`prune=True` のとき、極大な
参照だけを残す。

```python
LB = [3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258]
LE = [0]*8 + [1]*4 + [2]*4 + [3]*4 + [4]*4 + [5]*4 + [0]
DB = [1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,
      4097,6145,8193,12289,16385,24577]
DE = [0]*4 + [e for e in range(1, 14) for _ in (0, 1)]
def lc(n):
    return min((7 if k < 23 else 8) + LE[k] for k in range(29) if LB[k] <= n < LB[k] + 2**LE[k])
def dc(n):
    return next(5 + DE[k] for k in range(30) if DB[k] <= n < DB[k] + 2**DE[k])

def opt(d, prune=False):
    n = len(d); o = [0] * (n + 1)
    for i in range(n - 1, -1, -1):
        best = (8 if d[i] < 144 else 9) + o[i + 1]
        near = {}  # 長さ → 最も近い距離
        for k in range(1, min(i, 32768) + 1):
            m = 0
            while m < 258 and i + m < n and d[i + m] == d[i + m - k]: m += 1
            for l in range(3, m + 1): near.setdefault(l, k)
        for l, k in near.items():
            if prune and l + 1 in near and dc(near[l + 1]) <= dc(k) and lc(l + 1) <= lc(l):
                continue
            best = min(best, lc(l) + dc(k) + o[i + l])
        o[i] = best
    return o

x = b'efgXabcdeYabcdefg'
print(opt(x)[0], opt(x, prune=True)[0])  # 107 109
```
