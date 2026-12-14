# PNG と zlib の仕様（規則で書いた関係）と証明

「8 ビット RGBA の画像」と「PNG ファイル」の関係を Prolog の節で書き、同じ規則を Lean の
`inductive` に写して、`Png.encode` がその関係を満たすことを証明しました。

仕様は 2 通りあります。

- **形の仕様**（`png_spec.pl`, `deflate_spec.pl`）: 画像とファイルの両方を与えて、対応しているかを確かめる規則。
- **操作的意味論**（`png_step.pl`）: 状態が 1 歩ずつ移る規則。画像から順にたどると、ファイルができる。

| ファイル | 中身 |
|---|---|
| `others/prolog/png_spec.pl` | 仕様（カットと破壊的代入なし） |
| `Hlang/PngSpec.lean` | 仕様を `inductive` に写したもの。実装は読み込まない |
| `others/prolog/deflate_spec.pl`, `Hlang/DeflateSpec.lean` | zlib と DEFLATE の仕様 |
| `Hlang/PngSpecProofs.lean` | `Png.encode` が仕様を満たすことの証明 |
| `Hlang/DeflateSpecProofs.lean` | `Zlib.compress` が仕様を満たすことの証明 |
| `others/prolog/png_step.pl`, `Hlang/PngStep.lean` | 操作的意味論 |
| `Hlang/PngStepProofs.lean` | 実装が遷移の列になること、遷移の結果が形の仕様を満たすことの証明 |

## 対応

| Prolog | Lean |
|---|---|
| `png/5` | `Png` |
| `rows/3` | `Rows` |
| `scanlines/3` | `Scanlines` |
| `filter_type/1` | `FilterType` |
| `line/6` | `Line` |
| `predict/5` | `Predict` |
| `paeth/4`, `distances/6` | `Paeth`, `distA`・`distB`・`distC` |
| `be32/3` | `Be32` |
| `crc_step/2`, `crc_steps/3`, `crc_bytes/3`, `crc/2` | `CrcStep`, `CrcSteps`, `CrcBytes`, `Crc` |
| `chunk/4`, `idats/3` | `Chunk`, `Idats` |
| `zlib/2`, `adler/4` | `Zlib`, `Adler` |
| `blocks/5`, `block/6` | `Blocks`, `Block` |
| `body/6`, `copy/4` | `Body`, `Copy` |
| `tables/4`, `lengths/6`, `run/5` | `Tables`, `Lengths`, `Run` |
| `codeword/3`, `valid_lengths/1` | `Codeword`, `ValidLengths` |

この写しは手で行ったもので、2 つが同じであることは機械では確かめていません。

## 定理

```lean
theorem encode_sound (img : Image) (file : ByteArray) (h : encode img = .ok file) :
    PngSpec.Png DeflateSpec.Zlib img.width img.height img.rgba.data.toList file.data.toList
```

`encode_succeeds` と合わせると、大きさと長さが正しい画像には、仕様を満たすファイルが必ず書き出されます。

仕様は実装より広く、行ごとのフィルタはどれでもよく、IDAT はいくつに分けても構いません。

```lean
theorem compress_sound (data : ByteArray) :
    DeflateSpec.Zlib data.data.toList (compress data).data.toList
```

## 操作的意味論

3 つの機械を順に動かし、最後に枠（チャンクと zlib の見出し）を組み立てます。

| 機械 | 状態 | 1 歩 |
|---|---|---|
| `fstep` / `FStep` | 残りの行、書いた生データ | 行を始める（フィルタを選ぶ）、1 バイトかける、行を終える |
| `lstep` / `LStep` | 残りの入力、出力済み、トークン列 | 1 バイトそのまま、または「長さと距離」 |
| `bstep` / `BStep` | モード、トークン列、出力済み、ビット列 | ブロックを始める・閉じる、トークン 1 つを書く、無圧縮で書く |

```lean
theorem encode_runs (img : Image) (file : ByteArray) (h : encode img = .ok file) :
    Encodes img.width img.height img.rgba.data.toList file.data.toList

theorem encodes_sound (e : Encodes w h rgba file) :
    PngSpec.Png DeflateSpec.Zlib w h rgba file
```

- `encode_runs`: 実装が書き出すファイルは、この遷移の列の 1 つで作れます。
- `encodes_sound`: 遷移のどれを選んでも、できたファイルは形の仕様を満たします。

`encode_runs` は「同じ結果に至る実行がある」という主張です。実装の内部の手順が 1 歩ずつ対応する、という主張ではありません。

Prolog の `encode/4` が最初に見つける実行は、フィルタなし、一致なし、固定ハフマンの 1 ブロックです。
動的ハフマンの表を書く向きの規則は、Prolog では列挙になるため、実際には使えません（Lean の規則は同じ形です）。

## 証明のために実装を変えた所

- 動的ハフマンの表は、仕様どおりの正準符号になっているかを実行時に検査してから使います（`rfcPlan`）。
  `canonical` 関数そのものの正しさは証明していません。通らなければ固定か無圧縮にします。
- `adler32` のループを再帰にしました。
- 圧縮の出力は、205 通りの入力で変更前と同じでした。

## まだできていないこと

- 枠の組み立て（チャンク、CRC、Adler-32）は、遷移ではなく関係のままです。
- 読み込み（`decode`）の操作的意味論。
- **逆向き**（仕様を満たすファイルは、どれも `decode` で読める）は証明していません。
- PNG の仕様の範囲は 8 ビット RGBA と、`IHDR`・`IDAT`・`IEND` だけです。
- 公理には `native_decide` 由来のものが含まれます（固定ハフマンの表と、長さ・距離の符号の総当たり確認）。

## Prolog 版の実装

`others/prolog/` の `zlib.pl` と `png.pl` は、SWI-Prolog で書いた圧縮・展開・PNG の読み書きです。
こちらは手続き的に書いた実装で、仕様ではありません。圧縮は遅く、偏りの大きい 2 万バイトで約 14 秒かかります。

```sh
python3 test/check_prolog.py   # 実装の照合と、仕様の検査
```

## 固定ハフマンでの最適な区切り（`Hlang/Optimal.lean`）

固定ハフマンでは各記号のビット数が決まっているので、区切り方は「位置を地点とする最短経路」になる。
後ろの位置から順に最小値を求めて道を選ぶ（動的計画法）。

| 定理 | 内容 |
|---|---|
| `Hlang.Optimal.optimal_correct` | `optimalBits` は、固定ハフマンのブロックでもとのデータを表す |
| `Hlang.Optimal.optimal_minimal` | 固定ハフマンのブロックだけでそのデータを表すビット列は、どれもそれ以上長い |
| `Hlang.Optimal.fixed_blocks` | 固定ハフマンのブロックの列は、仕様の `Blocks` でもある |

下界は `DeflateSpec` のビット列について述べている。

含まないもの:

- 無圧縮ブロックと動的ハフマンを含めた最小ではない。乱数のようなデータは、無圧縮の方が短い。
- `Zlib.compress` には組み込んでいない。
- 時間は最悪でデータの長さの 2 乗になり、大きなデータは想定していない。
- 有限個の場合の確認に `native_decide` を使っている（Lean のコンパイラも信頼する）。

## 符号表を 1 つ決めたときの最適な区切り（`Hlang/OptimalTable.lean`）

任意の符号長の表 `lit`, `dst`（`ValidLengths`）について、ブロックの中身が最短になる区切り方を求める。

| 定理 | 内容 |
|---|---|
| `Hlang.Optimal.bestBody_correct` | `bestBody` の結果は、仕様の `Body` としてデータを表す |
| `Hlang.Optimal.bestBody_minimal` | 同じ表でデータを表す `Body` があれば、`bestBody` はそれ以下の長さで答える |

固定ハフマンとの違い:

- 符号のない記号は使えないので、書けないこともある。
- 近い距離の方が安いとは限らないので、すべての距離を比べる。
- 長さ 258 の 2 通りの書き方を両方比べる。

動的ハフマンのブロック 1 個については、次も証明した。

| 定理 | 内容 |
|---|---|
| `Hlang.Optimal.dynBlock_split` | 仕様の動的ハフマンのブロックは、表の部分と中身の部分に分けられる |
| `Hlang.Optimal.dynBlock_best` | 表の部分をそのままにして中身を `bestBody` にすると、長くならず、仕様も満たす |

含まないもの: 表の選び方、表の書き方を短くすること、ブロックの分け方。時間は非常に遅く、短いデータ向け。
