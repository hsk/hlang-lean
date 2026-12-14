/-!
256 色 BMP の RLE8 圧縮の仕様（規則で書いた関係）。実装（`Hlang.Bmp`）は読み込まない。

扱うのは、すべての画素を順に書く列だけ。画素を飛ばす命令（`00 02`）と、行の途中で
行を終える書き方は含まない。
-/

namespace Hlang.BmpSpec

/-- 1 つの命令: (バイト列, 表す画素) -/
inductive Item : List UInt8 → List UInt8 → Prop
  /-- 繰り返し: `n v` -/
  | run {n v} : 1 ≤ n → n ≤ 255 → Item [n.toUInt8, v] (List.replicate n v)
  /-- そのまま: `00 n 画素… [詰め物]`。全体を偶数バイトにする -/
  | absolute {xs pad} : 3 ≤ xs.length → xs.length ≤ 255 → pad.length = xs.length % 2 →
      Item (0 :: xs.length.toUInt8 :: (xs ++ pad)) xs

/-- 1 行ぶんの命令の並び -/
inductive Line : List UInt8 → List UInt8 → Prop
  | nil : Line [] []
  | cons {bytes pixels more rest} :
      Item bytes pixels → Line more rest → Line (bytes ++ more) (pixels ++ rest)

/-- 全体。行はファイルに書く順（下の行が先）。行の終わりは `00 00`、全体の終わりは `00 01` -/
inductive Rle8 : List (List UInt8) → List UInt8 → Prop
  | last {bytes row} : Line bytes row → Rle8 [row] (bytes ++ [0, 1])
  /-- 最後の行にも行の終わりを書いてよい -/
  | lastEol {bytes row} : Line bytes row → Rle8 [row] (bytes ++ [0, 0, 0, 1])
  | cons {bytes row rows rest} :
      Line bytes row → rows ≠ [] → Rle8 rows rest → Rle8 (row :: rows) (bytes ++ 0 :: 0 :: rest)

end Hlang.BmpSpec
