import Hlang.Zlib

/-!
PNG の読み書き（外部ライブラリなし）。

* `decode`: 全色形式・全ビット深度を 8 ビット RGBA にする。16 ビットは上位バイトだけ残す。
  インターレース（Adam7）は扱わない。
* `encode`: 8 ビット RGBA で書く。行ごとにフィルタを選び、`Zlib.compress` で圧縮する。
-/

namespace Hlang.Png

structure Image where
  width : Nat
  height : Nat
  /-- 左上から行順に R, G, B, A。長さは `width * height * 4` -/
  rgba : ByteArray

/-- 読み込む画素数の上限（壊れたファイルで巨大な確保をしないため） -/
def maxPixels : Nat := 1 <<< 26

/-! ## チェックサム -/

private def crcTable : Array UInt32 :=
  Array.ofFn (n := 256) fun n => Id.run do
    let mut c : UInt32 := n.val.toUInt32
    for _ in [0:8] do
      c := if c &&& 1 == 1 then (0xedb88320 : UInt32) ^^^ (c >>> 1) else c >>> 1
    return c

private def crc32 (b : ByteArray) (start stop : Nat) : UInt32 := Id.run do
  let mut c : UInt32 := 0xffffffff
  for i in [start:stop] do
    c := crcTable[((c ^^^ b[i]!.toUInt32) &&& 0xff).toNat]! ^^^ (c >>> 8)
  return c ^^^ 0xffffffff

private def be32 (b : ByteArray) (i : Nat) : Nat :=
  b[i]!.toNat <<< 24 ||| b[i+1]!.toNat <<< 16 ||| b[i+2]!.toNat <<< 8 ||| b[i+3]!.toNat

private def pushBe32 (b : ByteArray) (v : UInt32) : ByteArray :=
  b.push (v >>> 24).toUInt8 |>.push (v >>> 16).toUInt8 |>.push (v >>> 8).toUInt8 |>.push v.toUInt8

/-! ## フィルタ -/

private def paeth (a b c : UInt8) : UInt8 :=
  let p : Int := (a.toNat : Int) + b.toNat - c.toNat
  let pa := (p - a.toNat).natAbs
  let pb := (p - b.toNat).natAbs
  let pc := (p - c.toNat).natAbs
  if pa ≤ pb && pa ≤ pc then a else if pb ≤ pc then b else c

/-- 予測値。a は左、b は上、c は左上 -/
private def predict (filter : Nat) (a b c : UInt8) : UInt8 :=
  match filter with
  | 1 => a
  | 2 => b
  | 3 => ((a.toNat + b.toNat) / 2).toUInt8
  | 4 => paeth a b c
  | _ => 0

private def unfilter (raw : ByteArray) (rowBytes height bpp : Nat) : Except String ByteArray := do
  let mut out := ByteArray.emptyWithCapacity (rowBytes * height)
  for y in [0:height] do
    let filter := raw[y * (rowBytes + 1)]!.toNat
    if filter > 4 then throw "フィルタ番号が不正"
    for x in [0:rowBytes] do
      let i := y * rowBytes + x
      let a := if x ≥ bpp then out[i - bpp]! else 0
      let b := if y > 0 then out[i - rowBytes]! else 0
      let c := if x ≥ bpp && y > 0 then out[i - rowBytes - bpp]! else 0
      out := out.push (raw[y * (rowBytes + 1) + 1 + x]! + predict filter a b c)
  return out

/-- 行ごとに、差分を符号付きとみた絶対値の和が最小のフィルタを選ぶ -/
private def filterRows (data : ByteArray) (rowBytes height bpp : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity ((rowBytes + 1) * height)
  for y in [0:height] do
    let mut best := ByteArray.empty
    let mut bestFilter := 0
    let mut bestCost := 0
    for filter in [0:5] do
      let mut row := ByteArray.emptyWithCapacity rowBytes
      let mut cost := 0
      for x in [0:rowBytes] do
        let i := y * rowBytes + x
        let a := if x ≥ bpp then data[i - bpp]! else 0
        let b := if y > 0 then data[i - rowBytes]! else 0
        let c := if x ≥ bpp && y > 0 then data[i - rowBytes - bpp]! else 0
        let v := data[i]! - predict filter a b c
        row := row.push v
        cost := cost + min v.toNat (256 - v.toNat)
      if filter == 0 || cost < bestCost then
        best := row
        bestFilter := filter
        bestCost := cost
    out := (out.push bestFilter.toUInt8).append best
  return out

/-! ## PNG -/

private def signature : ByteArray := ⟨#[0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a]⟩

private def chunk (out : ByteArray) (type : String) (body : ByteArray) : ByteArray :=
  let part := type.toUTF8.append body
  pushBe32 ((pushBe32 out body.size.toUInt32).append part) (crc32 part 0 part.size)

def encode (img : Image) : Except String ByteArray := do
  let { width, height, rgba } := img
  if width == 0 || height == 0 || width * height > maxPixels then throw "画像の大きさが範囲外"
  if rgba.size != width * height * 4 then throw "画素データの長さが合わない"
  let header := pushBe32 (pushBe32 .empty width.toUInt32) height.toUInt32
    |>.push 8 |>.push 6 |>.push 0 |>.push 0 |>.push 0
  let out := chunk signature "IHDR" header
  let out := chunk out "IDAT" (Zlib.compress (filterRows rgba (width * 4) height 4))
  return chunk out "IEND" .empty

/-- 画素の並びを RGBA にする -/
private def toRgba (pix : ByteArray) (width height depth color rowBytes : Nat)
    (palette trns : ByteArray) : Except String ByteArray := do
  let channels := match color with | 2 => 3 | 4 => 2 | 6 => 4 | _ => 1
  -- y 行目の k 番目の値（パックされたまま、または 16 ビット）
  let sample (y k : Nat) : Nat :=
    if depth == 8 then pix[y * rowBytes + k]!.toNat
    else if depth == 16 then
      pix[y * rowBytes + 2 * k]!.toNat * 256 + pix[y * rowBytes + 2 * k + 1]!.toNat
    else
      (pix[y * rowBytes + k * depth / 8]!.toNat >>> (8 - depth - k * depth % 8)) % (1 <<< depth)
  let to8 (v : Nat) : UInt8 :=
    if depth == 16 then (v / 256).toUInt8 else (v * 255 / ((1 <<< depth) - 1)).toUInt8
  -- 透明色の指定（グレーと RGB）
  let key (i : Nat) : Nat := trns[2 * i]!.toNat * 256 + trns[2 * i + 1]!.toNat
  let mut out := ByteArray.emptyWithCapacity (width * height * 4)
  for y in [0:height] do
    for x in [0:width] do
      let v (c : Nat) := sample y (x * channels + c)
      match color with
      | 0 =>
        let g := to8 (v 0)
        let a : UInt8 := if trns.size ≥ 2 && v 0 == key 0 then 0 else 255
        out := out.push g |>.push g |>.push g |>.push a
      | 2 =>
        let a : UInt8 :=
          if trns.size ≥ 6 && v 0 == key 0 && v 1 == key 1 && v 2 == key 2 then 0 else 255
        out := out.push (to8 (v 0)) |>.push (to8 (v 1)) |>.push (to8 (v 2)) |>.push a
      | 3 =>
        let i := v 0
        if 3 * i + 2 ≥ palette.size then throw "パレット番号が範囲外"
        let a : UInt8 := if i < trns.size then trns[i]! else 255
        out := out.push palette[3*i]! |>.push palette[3*i+1]! |>.push palette[3*i+2]! |>.push a
      | 4 =>
        let g := to8 (v 0)
        out := out.push g |>.push g |>.push g |>.push (to8 (v 1))
      | _ =>
        out := out.push (to8 (v 0)) |>.push (to8 (v 1)) |>.push (to8 (v 2)) |>.push (to8 (v 3))
  return out

def decode (file : ByteArray) : Except String Image := do
  if file.size < 8 || (file.extract 0 8).data != signature.data then throw "PNG ではない"
  let mut pos := 8
  let mut header : Option ByteArray := none
  let mut palette := ByteArray.empty
  let mut trns := ByteArray.empty
  let mut idat := ByteArray.empty
  let mut ended := false
  while !ended do
    if pos + 12 > file.size then throw "ファイルが途中で終わっている"
    let len := be32 file pos
    if pos + 12 + len > file.size then throw "チャンクが途中で終わっている"
    if be32 file (pos + 8 + len) != (crc32 file (pos + 4) (pos + 8 + len)).toNat then
      throw "CRC が一致しない"
    let type := file.extract (pos + 4) (pos + 8)
    let body := file.extract (pos + 8) (pos + 8 + len)
    if type.data == "IHDR".toUTF8.data then header := some body
    else if type.data == "PLTE".toUTF8.data then palette := body
    else if type.data == "tRNS".toUTF8.data then trns := body
    else if type.data == "IDAT".toUTF8.data then idat := idat.append body
    else if type.data == "IEND".toUTF8.data then ended := true
    else if type[0]!.toNat &&& 0x20 == 0 then throw "知らない必須チャンクがある"
    pos := pos + 12 + len
  let some h := header | throw "IHDR がない"
  if h.size != 13 then throw "IHDR の長さが不正"
  let width := be32 h 0
  let height := be32 h 4
  let depth := h[8]!.toNat
  let color := h[9]!.toNat
  if width == 0 || height == 0 || width * height > maxPixels then throw "画像の大きさが範囲外"
  let depths := match color with
    | 0 => [1, 2, 4, 8, 16]
    | 3 => [1, 2, 4, 8]
    | 2 | 4 | 6 => [8, 16]
    | _ => []
  if !depths.contains depth then throw "色形式とビット深度の組が不正"
  if h[10]! != 0 || h[11]! != 0 then throw "圧縮方式かフィルタ方式が不正"
  if h[12]! != 0 then throw "インターレースは未対応"
  let channels := match color with | 2 => 3 | 4 => 2 | 6 => 4 | _ => 1
  let rowBytes := (width * channels * depth + 7) / 8
  let size := (rowBytes + 1) * height
  let raw ← Zlib.decompress idat size
  if raw.size != size then throw "画素データが足りない"
  let pix ← unfilter raw rowBytes height (max 1 (channels * depth / 8))
  let rgba ← toRgba pix width height depth color rowBytes palette trns
  return { width, height, rgba }

end Hlang.Png
