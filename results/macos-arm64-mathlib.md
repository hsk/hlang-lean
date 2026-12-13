# Mathlib を入れた場合の大きさ（macOS arm64、Lean 4.36.0、Mathlib v4.36.0）

`Mathlib.Data.Nat.Basic` を import する1ファイルのプロジェクトを作り、`lake update` と `lake build` をした後の値。
`lake update` はビルド済みの Mathlib 全体（9117 ファイル）をダウンロードした。

| 場所 | 大きさ |
|---|---|
| プロジェクトの `.lake`（全体） | 7.3 GB |
| 　うち Mathlib のビルド成果物 | 6.7 GB |
| 　うち Mathlib のソースと git | 約 0.16 GB |
| 　うち他の依存パッケージ | 約 0.4 GB |
| 自分のコードのビルド成果物 | 168 KB |
| ダウンロードキャッシュ（通常は `~/.cache/mathlib`） | 0.46 GB |
| ツールチェイン（`~/.elan`） | 増減なし |

依存はプロジェクトごとの `.lake/packages/` に置かれる。
