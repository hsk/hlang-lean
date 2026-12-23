# hlang-lean

[HLang](https://github.com/hsk/HLang) のツールを Lean 4 に移植し、OCaml 版と比べる実験。
比較用に Rust・C・C++ 版も置く。比べるのは、ビルド時間、ビルド用ディレクトリのサイズ、
実行性能、Windows・macOS・Linux での環境構築の手間。

移植したのは Z80 アセンブラです。移植元は `src/asm.ml` です。

ほかに、比較とは別の Lean だけのモジュールとして、zlib 形式の圧縮と展開（`Hlang/Zlib.lean`）、
PNG の読み書き（`Hlang/Png.lean`、インターレースは未対応）、
アニメーション GIF の読み書き（`Hlang/Gif.lean`）があります。

`Hlang/ZlibProofs.lean` は、ビット列の往復、固定ハフマン符号の復号、LZ77 の往復を証明しています。
全体の往復（`data.size ≤ limit` なら `decompress (compress data) limit = .ok data`）を証明しています。
固定ハフマンだけを使う `compressFixed` も同様です。
`Hlang/PngProofs.lean` は、大きさが範囲内の画像なら PNG の `encode` が必ず成功し、`decode` すると元に戻ることを証明しています。
圧縮結果が無圧縮の大きさ（元のデータとヘッダ・CRC）を超えないことも証明しています。

GIF アニメは、次の道具で PNG の連番に分けたり、まとめたりできます。

```sh
lake exe giftool split 入力.gif 出力フォルダ
lake exe giftool join 出力.gif --delay 10 --loop 0 出力フォルダ/frame_*.png
```

表示時間の単位は 1/100 秒で、`--delay 10,20,30` のようにフレームごとにも指定できます。
`--loop 0` は無限に繰り返します。1 フレームの色が 256 色（透過ありなら 255 色）を超えると減色します。

Z80 の逆アセンブラ（`Hlang/Dis.lean`）は、OCaml 版 hlang の `src/dis.ml` の移植です。

```sh
lake exe z80dis --org 0x4000 ファイル                                  # 番地・バイト列・命令の一覧
lake exe z80dis --zma --org 0x4000 --data 0x4100-0x4200 ファイル       # zma で組み立て直せる形
```

`--data` の範囲（終わりは含まない）は、命令として読まずに `db` にします。
`Hlang/DisProofs.lean` は、逆アセンブルした行を組み立て直すと元のバイナリになることを証明しています。
証明した性質の一覧は [docs/disassembler-notes.md](docs/disassembler-notes.md) にあります。

見つかった問題と修正、残っていることは [docs/zlib-image-notes.md](docs/zlib-image-notes.md) にあります。

SWI-Prolog で書いた zlib・PNG（`others/prolog/`）と、PNG・zlib の仕様を Prolog の節と Lean の `inductive` で
書いて実装が満たすことを証明した記録は [docs/png-spec.md](docs/png-spec.md) にあります。

固定ハフマンで出力が最短になる LZ77 の区切り方は、`Hlang/Optimal.lean` で証明しました。
符号表を 1 つ決めたときの最短は、`Hlang/OptimalTable.lean` で証明しました。
動的ハフマンを含む DEFLATE の最短の圧縮は、符号表の候補が有限なので理論上は多項式時間で解けると考えています（未証明）。
ただし定数が大きすぎて実行できません。実用になる厳密な解法は、私は知りません。知っている方は教えてください。

256 色の BMP（無圧縮と RLE8）の実装と、最短の RLE8 の証明は [docs/bmp.md](docs/bmp.md) にあります。

JPEG の読み書き（読むのはベースラインとプログレッシブ、書くのはベースライン）と、量子化した係数がファイルを通しても変わらないことの証明は [docs/jpeg.md](docs/jpeg.md) にあります。

| 版 | 場所 |
|---|---|
| Lean | `Hlang/Asm.lean` |
| OCaml（移植元の写し） | `others/ocaml/` |
| Rust | `others/rust/` |
| C | `others/c/` |
| C++ | `others/cpp/` |

データの持ち方（命令名とレジスタ名は文字列、式は木）と、2回なめる手順はそろえています。
各言語で自然な書き方にしたため、次の点は同じではありません。

- C 版はノードを解放しない。
- 命令名の表引きは、言語ごとに `match`、線形探索、ハッシュ表と違う。
- OCaml 版には、他の版にないコンパイラ用の表（`prims`、`writes`）が残っている。

## 必要なもの

- Lean: [elan](https://github.com/leanprover/elan)（版は `lean-toolchain` が指定）
- 比較と計測: OCaml 5 と dune、Rust、C/C++ コンパイラ、CMake（あれば Ninja）、Python 3

## 使い方

```sh
lake build                 # Lean 版をビルド
lake test                  # 全 703 命令を照合（Lean だけでよい）
python3 bench/check.py     # 全版を照合
python3 test/check_codecs.py  # zlib・PNG・GIF・JPEG を照合（GIF と JPEG は Pillow が必要）
python3 bench/run.py > results/名前.md   # 全版を測る（ビルドし直すので数分かかる）
python3 bench/sizes.py > results/名前-sizes.md  # ビルド用ディレクトリの内訳を測る
```
