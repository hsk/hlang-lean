# 不具合があった版と、書き換える前の版

比較と記録のために残した写しです。ビルドの対象には入りません。
経緯は [../docs/zlib-image-notes.md](../docs/zlib-image-notes.md) にあります。

| ファイル | 内容 |
|---|---|
| `Zlib.before-proofs.lean` | 証明のために書き換える前の版（`while` を使う）。範囲外読み出しはない |
| `Zlib.lzstep-out-of-bounds.lean` | 書き換えた直後の版。圧縮のたびに `PANIC: index out of bounds` が出る |
| `Zlib.slow-compress.lean` | 往復の証明のために組み替えた直後の版。出力は同じで、圧縮が遅い（一様な乱数で約 1.4 倍） |
| `Gif.background-filled.lean` | 透過アニメを書き出すと、Pillow で背景が塗られる版 |

当時の写しを保存していたのは `before-proofs` と `lzstep-out-of-bounds` の 2 つです。ほかの 2 つは写しがないため、
今のコードから修正だけを戻して作り直しました（`slow-compress` は、位置のリストとトークンのリストを使う点は
そのままで、速度の修正のうち最初の 2 つを戻したものです）。

1 ファイルを型検査するには `lake env lean history/ファイル名` を実行します。
不具合のある版を `Hlang/` の対応するファイルと差し替えると、`test/check_codecs.py` が失敗します
（`Zlib.lzstep-out-of-bounds.lean` は `compressFixed` がない版なので、
`test/CodecTool.lean` の呼び出しを `compress` に変え、`Hlang/ZlibProofs.lean` の import を外す必要があります）。
