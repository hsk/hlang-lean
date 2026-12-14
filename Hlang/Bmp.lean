/-!
256 色（8 ビット、色表あり）の BMP の読み書き。格納方法は無圧縮（BI_RGB）と RLE8。

書くときは短い方を選ぶ。RLE8 は、各位置から行末までの最短を後ろから求める（動的計画法）。
1 つの位置で調べる命令は高々 508 通りなので、時間は画素数に比例する。
-/

namespace Hlang.Bmp

/-! ## RLE8 を書く -/

structure Move where
  cost : Nat
  width : Nat
  absolute : Bool

/-- 詰め物を含めた「そのまま」の命令の長さ -/
def absCost (n : Nat) : Nat := 2 + n + n % 2

/-- 位置の画素 `x` と、その後ろ `xs` から始まる命令の候補 -/
def moves (x : UInt8) (xs : List UInt8) : List Move :=
  let near := (x :: xs).take 255
  let same := (near.takeWhile (· == x)).length
  (List.range' 1 same).map (fun n => ⟨2, n, false⟩) ++
    (List.range' 3 (near.length - 2)).map (fun n => ⟨absCost n, n, true⟩)

def bytesOf (x : UInt8) (xs : List UInt8) (m : Move) : List UInt8 :=
  if m.absolute then
    0 :: m.width.toUInt8 :: ((x :: xs).take m.width ++ List.replicate (m.width % 2) 0)
  else [m.width.toUInt8, x]

/-- ある位置から行末までの (バイト数, バイト列) -/
abbrev Entry := Nat × List UInt8

def after (rest : List Entry) (w : Nat) : Entry := rest[w - 1]?.getD (0, [])

def better (rest : List Entry) (best m : Move) : Move :=
  if m.cost + (after rest m.width).1 < best.cost + (after rest best.width).1 then m else best

def step (x : UInt8) (xs : List UInt8) (rest : List Entry) : Entry :=
  let m := (moves x xs).foldl (better rest) ⟨2, 1, false⟩
  (m.cost + (after rest m.width).1, bytesOf x xs m ++ (after rest m.width).2)

/-- 行の各位置の最短。先頭が行頭 -/
def table : List UInt8 → List Entry
  | [] => [(0, [])]
  | x :: xs =>
    let rest := table xs
    step x xs rest :: rest

/-- 1 行を最短の命令の列にする -/
def encodeLine (row : List UInt8) : List UInt8 := ((table row).head?.getD (0, [])).2

/-- 行はファイルに書く順。最後の行の後は `00 01` だけを書く -/
def encodeRle : List (List UInt8) → List UInt8
  | [] => [0, 1]
  | [row] => encodeLine row ++ [0, 1]
  | row :: rows => encodeLine row ++ 0 :: 0 :: encodeRle rows

/-! ## RLE8 を読む -/

/-- `cur` はいまの行。`fuel` は残りの命令数の上限 -/
def decodeRle : (fuel : Nat) → List UInt8 → (cur : List UInt8) → Option (List (List UInt8))
  | 0, _, _ => none
  | f + 1, 0 :: 0 :: rest, cur =>
    if rest = [0, 1] then some [cur] else (decodeRle f rest []).map (cur :: ·)
  | _ + 1, [0, 1], cur => some [cur]
  | f + 1, 0 :: n :: rest, cur =>
    let k := n.toNat
    if 3 ≤ k ∧ k + k % 2 ≤ rest.length then
      decodeRle f (rest.drop (k + k % 2)) (cur ++ rest.take k)
    else none
  | f + 1, n :: v :: rest, cur => decodeRle f rest (cur ++ List.replicate n.toNat v)
  | _ + 1, _, _ => none

/-! ## 無圧縮 -/

/-- 無圧縮の 1 行は 4 バイトの倍数にそろえる -/
def stride (w : Nat) : Nat := (w + 3) / 4 * 4

def encodeRaw (w : Nat) (rows : List (List UInt8)) : List UInt8 :=
  rows.flatMap fun row => row ++ List.replicate (stride w - w) 0

def decodeRaw (w : Nat) : (h : Nat) → List UInt8 → Option (List (List UInt8))
  | 0, _ => some []
  | h + 1, data =>
    if stride w ≤ data.length then
      (decodeRaw w h (data.drop (stride w))).map (data.take w :: ·)
    else none

/-! ## ファイル -/

structure Color where
  r : UInt8
  g : UInt8
  b : UInt8
  deriving Repr, DecidableEq

structure Image where
  width : Nat
  height : Nat
  palette : List Color
  /-- 色番号の行。上の行が先 -/
  rows : List (List UInt8)
  deriving Repr, DecidableEq

/-- 書き出せる画像 -/
structure Image.Valid (img : Image) : Prop where
  width_pos : 0 < img.width
  height_pos : 0 < img.height
  size : img.width * img.height ≤ 2 ^ 26
  height_eq : img.rows.length = img.height
  width_eq : ∀ row ∈ img.rows, row.length = img.width
  colors_pos : 0 < img.palette.length
  colors_le : img.palette.length ≤ 256

def le16 (n : Nat) : List UInt8 := [n.toUInt8, (n / 256).toUInt8]

def le32 (n : Nat) : List UInt8 :=
  [n.toUInt8, (n / 256).toUInt8, (n / 65536).toUInt8, (n / 16777216).toUInt8]

def paletteBytes (p : List Color) : List UInt8 := p.flatMap fun c => [c.b, c.g, c.r, 0]

/-- `compression`: 0 は無圧縮、1 は RLE8 -/
def file (img : Image) (compression : Nat) (data : List UInt8) : List UInt8 :=
  let offset := 54 + 4 * img.palette.length
  [0x42, 0x4d] ++ le32 (offset + data.length) ++ le32 0 ++ le32 offset ++
    le32 40 ++ le32 img.width ++ le32 img.height ++ le16 1 ++ le16 8 ++
    le32 compression ++ le32 data.length ++ le32 0 ++ le32 0 ++
    le32 img.palette.length ++ le32 0 ++ paletteBytes img.palette ++ data

/-- 無圧縮と RLE8 の短い方 -/
def encode (img : Image) : List UInt8 :=
  let raw := encodeRaw img.width img.rows.reverse
  let rle := encodeRle img.rows.reverse
  if rle.length < raw.length then file img 1 rle else file img 0 raw

def byteAt (l : List UInt8) (i : Nat) : Nat := (l[i]?.getD 0).toNat

def read32 (l : List UInt8) (i : Nat) : Nat :=
  byteAt l i + 256 * byteAt l (i + 1) + 65536 * byteAt l (i + 2) + 16777216 * byteAt l (i + 3)

def readPalette : Nat → List UInt8 → List Color
  | 0, _ => []
  | n + 1, b :: g :: r :: _ :: rest => ⟨r, g, b⟩ :: readPalette n rest
  | _ + 1, _ => []

/-- この形式の BMP（情報ヘッダ 40 バイト、8 ビット、下の行が先）だけを読む -/
def decode (f : List UInt8) : Option Image :=
  let offset := read32 f 10
  let w := read32 f 18
  let h := read32 f 22
  let compression := read32 f 30
  let colors := read32 f 46
  if f.take 2 = [0x42, 0x4d] ∧ read32 f 14 = 40 ∧ byteAt f 28 = 8 ∧ byteAt f 29 = 0 then
    let data := f.drop offset
    let rows :=
      if compression = 0 then decodeRaw w h data
      else if compression = 1 then decodeRle (data.length + 1) data []
      else none
    rows.map fun rows => ⟨w, h, readPalette colors (f.drop 54), rows.reverse⟩
  else none

end Hlang.Bmp
