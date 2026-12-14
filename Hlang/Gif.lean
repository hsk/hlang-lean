import Std.Data.HashMap
import Hlang.Lzw

/-!
GIF の読み書き（外部ライブラリなし）。アニメーションに対応する。

* `decode`: 各フレームを、重ね合わせた後の画面全体の RGBA にする。
  部分フレーム、透過色、消去方法、インターレースを扱う。
* `encode`: 画面全体の RGBA の列を書く。透過がなければ、前のフレームと違う矩形だけを書く。
  GIF の色数に収まらないフレームは、メディアンカットで減色する（ディザなし）。
  アルファは 128 未満を透明、それ以外を不透明とする。
-/

namespace Hlang.Gif

open Hlang.Lzw

structure Frame where
  /-- 左上から行順に R, G, B, A。長さは `width * height * 4` -/
  rgba : ByteArray
  /-- 表示時間。1/100 秒単位 -/
  delay : Nat := 10
  deriving Inhabited

structure Animation where
  width : Nat
  height : Nat
  frames : Array Frame
  /-- 繰り返し回数の指定。`some 0` は無限、`none` は指定なし（1 回だけ再生） -/
  loop : Option Nat := some 0

/-- 全フレームを合わせた画素数の上限（壊れたファイルで巨大な確保をしないため） -/
def maxPixels : Nat := 1 <<< 26

/-- `i` から `n` の手前まで `f` を重ねる。末尾再帰なので、大きな `n` でもスタックを使わない -/
@[specialize] def iter {α} (f : α → Nat → α) (n i : Nat) (a : α) : α :=
  if i < n then iter f n (i + 1) (f a i) else a
termination_by n - i

/-! ## 読み込み -/

structure Reader where
  data : ByteArray
  pos : Nat := 0

abbrev M := StateT Reader (Except String)

def byte : M Nat := do
  let r ← get
  if r.pos ≥ r.data.size then throw "ファイルが途中で終わっている"
  set { r with pos := r.pos + 1 }
  return r.data[r.pos]!.toNat

def word : M Nat := do
  let lo ← byte
  return lo + 256 * (← byte)

def take (n : Nat) : M ByteArray := do
  let r ← get
  if r.pos + n > r.data.size then throw "ファイルが途中で終わっている"
  set { r with pos := r.pos + n }
  return r.data.extract r.pos (r.pos + n)

/-- 長さ 0 で終わるサブブロックの並びをつなげる。`fuel` はファイルの大きさより大きければ足りる -/
def subBlocksGo : Nat → ByteArray → M ByteArray
  | 0, out => pure out
  | fuel + 1, out => do
    let n ← byte
    if n == 0 then pure out else subBlocksGo fuel (out.append (← take n))

def subBlocks : M ByteArray := do subBlocksGo ((← get).data.size + 1) .empty

/-- インターレースされた i 番目の行が、画像の何行目か -/
private def interlacedRows (height : Nat) : Array Nat := Id.run do
  let mut rows := #[]
  for (start, step) in [(0, 8), (4, 8), (2, 4), (1, 2)] do
    let mut y := start
    while y < height do
      rows := rows.push y
      y := y + step
  return rows

/-- 画像 1 枚の置き場所と色 -/
structure Picture where
  width : Nat
  height : Nat
  left : Nat
  top : Nat
  w : Nat
  h : Nat
  rows : Array Nat
  palette : ByteArray
  transparent : Option Nat
  pixels : ByteArray

/-- 画像の `i` 番目の画素を、画面に重ねる -/
@[inline] def drawPixel (p : Picture) (i : Nat) (canvas : ByteArray) : Except String ByteArray :=
  let row := i / p.w
  let x := i % p.w
  let y := p.top + (if p.rows.isEmpty then row else p.rows[row]!)
  let index := p.pixels[i]!.toNat
  if p.transparent != some index && p.left + x < p.width && y < p.height then
    if 3 * index + 2 ≥ p.palette.size then .error "色番号が範囲外"
    else
      let at_ := (y * p.width + p.left + x) * 4
      .ok ((((canvas.set! at_ p.palette[3 * index]!).set! (at_ + 1) p.palette[3 * index + 1]!).set!
        (at_ + 2) p.palette[3 * index + 2]!).set! (at_ + 3) 255)
  else .ok canvas

def draw (p : Picture) (canvas : ByteArray) : Except String ByteArray :=
  iter (fun r i => match r with
    | .ok c => drawPixel p i c
    | e => e) (p.w * p.h) 0 (.ok canvas)

/-- 消去方法 2: 画像の範囲を透明にする -/
def clearRect (width height left top w h : Nat) (canvas : ByteArray) : ByteArray :=
  iter (fun c y =>
    iter (fun c x =>
      iter (fun c k => c.set! ((y * width + x) * 4 + k) 0) 4 0 c) (min (left + w) width) left c)
    (min (top + h) height) top canvas

structure State where
  canvas : ByteArray
  frames : Array Frame := #[]
  loop : Option Nat := none
  -- 直前の Graphic Control Extension の内容。次の画像 1 枚にだけ効く
  delay : Nat := 0
  disposal : Nat := 0
  transparent : Option Nat := none

/-- 拡張ブロック（`0x21` の後ろ） -/
def extension (st : State) : M State := do
  let label ← byte
  let first ← byte
  if first == 0 then return st
  let block ← take first
  let rest ← subBlocks
  if label == 0xf9 && block.size == 4 then
    return { st with
      disposal := (block[0]!.toNat >>> 2) &&& 7
      delay := block[1]!.toNat + 256 * block[2]!.toNat
      transparent := if block[0]! &&& 1 != 0 then some block[3]!.toNat else none }
  else if label == 0xff && (block.data == "NETSCAPE2.0".toUTF8.data
      || block.data == "ANIMEXTS1.0".toUTF8.data) && rest.size ≥ 3 && rest[0]! == 1 then
    return { st with loop := some (rest[1]!.toNat + 256 * rest[2]!.toNat) }
  else return st

/-- 画像ブロック（`0x2c` の後ろ） -/
def image (width height : Nat) (global : ByteArray) (st : State) : M State := do
  let left ← word
  let top ← word
  let w ← word
  let h ← word
  let flags ← byte
  let palette ← if flags &&& 0x80 != 0 then take (3 <<< ((flags &&& 7) + 1)) else pure global
  let minSize ← byte
  let data ← subBlocks
  if w * h > maxPixels || (st.frames.size + 1) * width * height > maxPixels then
    throw "画像が大きすぎる"
  let pixels ← lzwDecode data minSize (w * h)
  let ⟨canvas, frames, loop, delay, disposal, transparent⟩ := st
  let saved := if disposal == 3 then some canvas else none
  let rows := if flags &&& 0x40 != 0 then interlacedRows h else #[]
  let canvas ← draw ⟨width, height, left, top, w, h, rows, palette, transparent, pixels⟩ canvas
  let frames := frames.push { rgba := canvas, delay }
  let canvas :=
    if disposal == 2 then clearRect width height left top w h canvas
    else saved.getD canvas
  return { canvas, frames, loop }

/-- ブロックを順に読む。`fuel` はファイルの大きさより大きければ足りる -/
def blocks (width height : Nat) (global : ByteArray) : Nat → State → M State
  | 0, _ => throw "知らないブロックがある"
  | fuel + 1, st => do
    match ← byte with
    | 0x3b => return st
    | 0x21 => blocks width height global fuel (← extension st)
    | 0x2c => blocks width height global fuel (← image width height global st)
    | _ => throw "知らないブロックがある"

def parse : M Animation := do
  let magic ← take 6
  if magic.data != "GIF89a".toUTF8.data && magic.data != "GIF87a".toUTF8.data then throw "GIF ではない"
  let width ← word
  let height ← word
  let flags ← byte
  let _background ← byte
  let _aspect ← byte
  if width == 0 || height == 0 || width * height > maxPixels then throw "画像の大きさが範囲外"
  let global ← if flags &&& 0x80 != 0 then take (3 <<< ((flags &&& 7) + 1)) else pure .empty
  let canvas := ByteArray.mk (Array.replicate (width * height * 4) 0)
  let st ← blocks width height global ((← get).data.size + 1) { canvas }
  if st.frames.isEmpty then throw "画像がない"
  return { width, height, frames := st.frames, loop := st.loop }

def decode (file : ByteArray) : Except String Animation :=
  (·.1) <$> parse.run { data := file }

/-! ## 減色 -/

/-- 色（0xRRGGBB）と画素数 -/
abbrev Count := Nat × Nat

def channel (color c : Nat) : Nat := (color >>> (16 - 8 * c)) &&& 0xff

/-- 幅が最も広い成分と、その幅 -/
private def widest (box : Array Count) : Nat × Nat := Id.run do
  let mut best := (0, 0)
  for c in [0:3] do
    let mut lo := 255
    let mut hi := 0
    for (color, _) in box do
      lo := min lo (channel color c)
      hi := max hi (channel color c)
    if hi - lo > best.2 then best := (c, hi - lo)
  return best

private def medianCut (colors : Array Count) (limit : Nat) : Array (Array Count) := Id.run do
  let score (box : Array Count) : Nat :=
    if box.size < 2 then 0 else (widest box).2 * box.foldl (· + ·.2) 0
  let mut boxes := #[(score colors, colors)]
  while boxes.size < limit do
    let mut best := 0
    for i in [1:boxes.size] do
      if boxes[i]!.1 > boxes[best]!.1 then best := i
    let (s, box) := boxes[best]!
    if s == 0 then break
    let c := (widest box).1
    let sorted := box.qsort fun a b => channel a.1 c < channel b.1 c
    let half := sorted.foldl (· + ·.2) 0 / 2
    -- 画素数が半分になる所で分ける。どちらも空にしない
    let mut cut := 0
    let mut sum := 0
    while cut < sorted.size - 1 && (cut == 0 || sum < half) do
      sum := sum + sorted[cut]!.2
      cut := cut + 1
    let low := sorted.extract 0 cut
    let high := sorted.extract cut sorted.size
    boxes := boxes.set! best (score low, low)
    boxes := boxes.push (score high, high)
  return boxes.map (·.2)

/-- 画面の `(x, y)` の色。透明なら `none` -/
@[inline] def color (rgba : ByteArray) (width x y : Nat) : Option Nat :=
  let i := (y * width + x) * 4
  if rgba[i + 3]! < 128 then none
  else some (rgba[i]!.toNat <<< 16 ||| rgba[i+1]!.toNat <<< 8 ||| rgba[i+2]!.toNat)

/-- 色ごとの画素数 -/
@[inline] def countColors (n : Nat) (col : Nat → Option Nat) : Std.HashMap Nat Nat :=
  iter (fun m i => match col i with
    | some c => m.insert c (m.getD c 0 + 1)
    | none => m) n 0 {}

@[inline] def anyClear (n : Nat) (col : Nat → Option Nat) : Bool :=
  iter (fun b i => b || (col i).isNone) n 0 false

/-- まとめた色の平均 -/
def average (box : Array Count) (c : Nat) : UInt8 :=
  let total := box.foldl (· + ·.2) 0
  let sum := box.foldl (fun s (color, n) => s + channel color c * n) 0
  ((sum + total / 2) / total).toUInt8

def paletteOf (boxes : Array (Array Count)) : ByteArray :=
  iter (fun p i =>
    let box := boxes[i]!
    ((p.push (average box 0)).push (average box 1)).push (average box 2)) boxes.size 0 .empty

def tableOf (boxes : Array (Array Count)) : Std.HashMap Nat Nat :=
  iter (fun t i => boxes[i]!.foldl (fun t x => t.insert x.1 i) t) boxes.size 0 {}

/-- 色番号の列。透明な画素は `clearIndex` -/
@[inline] def indices (n : Nat) (col : Nat → Option Nat) (table : Std.HashMap Nat Nat) (clearIndex : Nat) :
    ByteArray :=
  iter (fun p i =>
    let k := match col i with
      | some c => table.getD c 0
      | none => clearIndex
    p.push k.toUInt8) n 0 (ByteArray.emptyWithCapacity n)

/-- 矩形内の画素を色番号にする。`reserve` なら透明な画素がなくても透過色を作る。`(色表の RGB, 色番号の列, 透過色の番号)` -/
def index (rgba : ByteArray) (width left top w h : Nat) (reserve : Bool) :
    ByteArray × ByteArray × Option Nat :=
  let col := fun i => color rgba width (left + i % w) (top + i / w)
  let counts := countColors (w * h) col
  let clear := reserve || anyClear (w * h) col  -- 透過色の番号を必ず確保する
  let colors := (counts.toList.mergeSort fun a b => decide (a.1 ≤ b.1)).toArray
  let limit := if clear then 255 else 256
  let boxes := if colors.size ≤ limit then colors.map (#[·]) else medianCut colors limit
  let palette := paletteOf boxes
  let transparent := if clear then some boxes.size else none
  let palette := if clear then ((palette.push 0).push 0).push 0 else palette
  (palette, indices (w * h) col (tableOf boxes) boxes.size, transparent)

/-! ## 書き出し -/

def pushWord (b : ByteArray) (v : Nat) : ByteArray :=
  b.push v.toUInt8 |>.push (v >>> 8).toUInt8

/-- 2 枚の画面で違う画素を囲む矩形 `(left, top, width, height)`。同じなら 1 画素 -/
def changed (a b : ByteArray) (width height : Nat) : Nat × Nat × Nat × Nat :=
  let (x0, y0, x1, y1) := iter (fun (x0, y0, x1, y1) p =>
    let i := p * 4
    if a[i]! != b[i]! || a[i+1]! != b[i+1]! || a[i+2]! != b[i+2]! then
      (min x0 (p % width), min y0 (p / width), max x1 (p % width + 1), max y1 (p / width + 1))
    else (x0, y0, x1, y1)) (width * height) 0 (width, height, 0, 0)
  if x1 == 0 then (0, 0, 1, 1) else (x0, y0, x1 - x0, y1 - y0)

def opaque_ (rgba : ByteArray) : Bool :=
  iter (fun b i => b && !decide (rgba[4 * i + 3]! < 128)) (rgba.size / 4) 0 true

/-- 色表の番号に要るビット数。色は 256 以下 -/
def bitsFor (n : Nat) : Nat → Nat → Nat
  | 0, bits => bits
  | fuel + 1, bits => if 1 <<< bits < n then bitsFor n fuel (bits + 1) else bits

/-- 255 バイトずつに区切って、長さ 0 で終える -/
def chunks (data : ByteArray) (p : Nat) (out : ByteArray) : ByteArray :=
  if p < data.size then
    let n := min 255 (data.size - p)
    chunks data (p + n) ((out.push n.toUInt8).append (data.extract p (p + n)))
  else out.push 0
termination_by data.size - p

/-- `i` 番目のフレームのバイト列 -/
def frameBytes (width height : Nat) (solid : Bool) (frames : Array Frame) (i : Nat) : ByteArray :=
  let frame := frames[i]!
  let (left, top, w, h) :=
    if solid && decide (i > 0) then changed frames[i-1]!.rgba frame.rgba width height
    else (0, 0, width, height)
  let (palette, pixels, transparent) := index frame.rgba width left top w h (!solid)
  let bits := bitsFor (palette.size / 3) 8 1
  let disposal := if solid then 1 else 2
  let out := ByteArray.empty |>.push 0x21 |>.push 0xf9 |>.push 4
    |>.push (disposal * 4 + (if transparent.isSome then 1 else 0)).toUInt8
  let out := pushWord out frame.delay |>.push (transparent.getD 0).toUInt8 |>.push 0
  let out := out.push 0x2c
  let out := pushWord (pushWord (pushWord (pushWord out left) top) w) h
  let out := out.push (0x80 + bits - 1).toUInt8 |>.append palette
  let out := out.append ⟨Array.replicate ((3 <<< bits) - palette.size) 0⟩
  let minSize := max 2 bits
  let out := out.push minSize.toUInt8
  chunks (lzwEncode pixels minSize) 0 out

def header (width height : Nat) (loop : Option Nat) : ByteArray :=
  let out := pushWord (pushWord "GIF89a".toUTF8 width) height |>.push 0 |>.push 0 |>.push 0
  match loop with
  | some n =>
    let out := out.push 0x21 |>.push 0xff |>.push 11 |>.append "NETSCAPE2.0".toUTF8
      |>.push 3 |>.push 1
    pushWord out n |>.push 0
  | none => out

def encode (anim : Animation) : Except String ByteArray :=
  let { width, height, frames, loop := repeats } := anim
  if width == 0 || height == 0 || width > 65535 || height > 65535
      || width * height * frames.size > maxPixels then .error "画像の大きさが範囲外"
  else if frames.isEmpty then .error "フレームがない"
  else if frames.any (·.rgba.size != width * height * 4) then .error "画素データの長さが合わない"
  else if frames.any (·.delay > 65535) || repeats.any (· > 65535) then .error "表示時間か繰り返し回数が範囲外"
  else
    -- 透過があると差分を重ねられないので、毎回全体を描いて消す
    let solid := frames.all (opaque_ ·.rgba)
    let out := iter (fun out i => out.append (frameBytes width height solid frames i))
      frames.size 0 (header width height repeats)
    .ok (out.push 0x3b)

end Hlang.Gif
