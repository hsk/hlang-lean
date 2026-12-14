import Std.Data.HashMap
import Hlang.Zlib

/-!
GIF の読み書き（外部ライブラリなし）。アニメーションに対応する。

* `decode`: 各フレームを、重ね合わせた後の画面全体の RGBA にする。
  部分フレーム、透過色、消去方法、インターレースを扱う。
* `encode`: 画面全体の RGBA の列を書く。透過がなければ、前のフレームと違う矩形だけを書く。
  GIF の色数に収まらないフレームは、メディアンカットで減色する（ディザなし）。
  アルファは 128 未満を透明、それ以外を不透明とする。
-/

namespace Hlang.Gif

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

/-! ## LZW

証明のために、ループは再帰で書く。ビット列の書き込みは zlib と同じものを使う。 -/

/-- 下位ビットから詰めて読む。足りなければ `none` -/
def readBitsAt (data : ByteArray) (pos : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => ((data[pos / 8]!.toNat >>> (pos % 8)) &&& 1) + 2 * readBitsAt data (pos + 1) n

def readCode (data : ByteArray) (pos width : Nat) : Option Nat :=
  if pos + width > data.size * 8 then none else some (readBitsAt data pos width)

/-- `count` 画素に満たなければ 1 画素書き足す -/
def emit (count : Nat) (out : ByteArray) (b : UInt8) : ByteArray :=
  if out.size < count then out.push b else out

/-- 符号の語を書き足す。`fuel` は符号の値より大きければ足りる -/
def emitWord (count : Nat) (prefix_ : Array Nat) (suffix : Array UInt8) (clear : Nat) :
    Nat → Nat → ByteArray → ByteArray
  | 0, _, out => out
  | fuel + 1, c, out =>
    if c < clear then emit count out c.toUInt8
    else emit count (emitWord count prefix_ suffix clear fuel prefix_[c]! out) suffix[c]!

structure Dec where
  /-- 符号ごとの (1 つ前の符号, 末尾の値, 先頭の値) -/
  prefix_ : Array Nat
  suffix : Array UInt8
  first : Array UInt8
  out : ByteArray
  width : Nat
  avail : Nat
  old : Option Nat
  pos : Nat

/-- 1 回で 1 ビット以上読むので、`fuel` はビット数より大きければ足りる -/
def decLoop (data : ByteArray) (minSize count : Nat) : Nat → Dec → Except String ByteArray
  | 0, d => .ok d.out
  | fuel + 1, ⟨prefix_, suffix, first, out, width, avail, old, pos⟩ =>
    let clear := 1 <<< minSize
    if count ≤ out.size then .ok out else
    match readCode data pos width with
    | none => .ok out
    | some code =>
      let pos := pos + width
      if code == clear + 1 then .ok out
      else if code == clear then
        decLoop data minSize count fuel
          ⟨prefix_, suffix, first, out, minSize + 1, clear + 2, none, pos⟩
      else if code > avail || (old.isNone && code ≥ clear) then .error "LZW の符号が不正"
      else
        match old with
        | none =>
          decLoop data minSize count fuel
            ⟨prefix_, suffix, first, emitWord count prefix_ suffix clear 4097 code out, width, avail, some code, pos⟩
        | some o =>
          if avail < 4096 then
            let head := first[o]!
            -- code == avail は、いま作る語そのもの
            let last := if code == avail then head else first[code]!
            let prefix_ := prefix_.set! avail o
            let first := first.set! avail head
            let suffix := suffix.set! avail last
            let next := avail + 1
            let width' := if next == 1 <<< width && width < 12 then width + 1 else width
            decLoop data minSize count fuel
              ⟨prefix_, suffix, first, emitWord count prefix_ suffix clear 4097 code out, width', next, some code, pos⟩
          else if code ≥ 4096 then .error "LZW の符号が不正"
          else
            decLoop data minSize count fuel
              ⟨prefix_, suffix, first, emitWord count prefix_ suffix clear 4097 code out, width, avail, some code, pos⟩

def decInit (minSize count : Nat) : Dec :=
  { prefix_ := Array.replicate 4096 0
    suffix := Array.ofFn (n := 4096) fun i => i.val.toUInt8
    first := Array.ofFn (n := 4096) fun i => i.val.toUInt8
    out := ByteArray.emptyWithCapacity count
    width := minSize + 1, avail := (1 <<< minSize) + 2, old := none, pos := 0 }

/-- `count` 画素ぶんの色番号を取り出す -/
def lzwDecode (data : ByteArray) (minSize count : Nat) : Except String ByteArray := do
  if minSize < 1 || minSize > 8 then throw "LZW の最小符号長が不正"
  let out ← decLoop data minSize count (data.size * 8 + 1) (decInit minSize count)
  if out.size < count then throw "画素データが足りない"
  return out

structure Enc where
  w : Zlib.Writer
  /-- 語の符号 * 256 + 次の値 → 符号 -/
  table : Std.HashMap Nat Nat
  next : Nat
  width : Nat
  cur : Nat

def encStep (minSize : Nat) : Enc → Nat → Enc
  | ⟨w, table, next, width, cur⟩, k =>
    let clear := 1 <<< minSize
    let key := cur * 256 + k
    match table[key]? with
    | some code => ⟨w, table, next, width, code⟩
    | none =>
      let w := w.put cur width
      -- 読む側の表は 1 つ遅れて増えるので、超えてから幅を広げる
      let width' := if next + 1 > 1 <<< width && width < 12 then width + 1 else width
      if next + 1 == 4096 then ⟨w.put clear width', {}, clear + 2, minSize + 1, k⟩
      else ⟨w, table.insert key next, next + 1, width', k⟩

def encLoop (pixels : ByteArray) (minSize i : Nat) (e : Enc) : Enc :=
  if h : i < pixels.size then encLoop pixels minSize (i + 1) (encStep minSize e pixels[i].toNat) else e
termination_by pixels.size - i

def encInit (minSize first : Nat) : Enc :=
  let clear := 1 <<< minSize
  { w := Zlib.Writer.put { out := .empty } clear (minSize + 1), table := {}, next := clear + 2,
    width := minSize + 1, cur := first }

def encFinish (minSize : Nat) (e : Enc) : ByteArray :=
  let w := e.w.put e.cur e.width
  let width := if e.next == 1 <<< e.width && e.width < 12 then e.width + 1 else e.width
  (w.put ((1 <<< minSize) + 1) width).align.out

/-- `pixels` は空でなく、値は `2 ^ minSize` 未満であること -/
def lzwEncode (pixels : ByteArray) (minSize : Nat) : ByteArray :=
  encFinish minSize (encLoop pixels minSize 1 (encInit minSize pixels[0]!.toNat))

/-! ## 読み込み -/

private structure Reader where
  data : ByteArray
  pos : Nat := 0

private abbrev M := StateT Reader (Except String)

private def byte : M Nat := do
  let r ← get
  if r.pos ≥ r.data.size then throw "ファイルが途中で終わっている"
  set { r with pos := r.pos + 1 }
  return r.data[r.pos]!.toNat

private def word : M Nat := do
  let lo ← byte
  return lo + 256 * (← byte)

private def take (n : Nat) : M ByteArray := do
  let r ← get
  if r.pos + n > r.data.size then throw "ファイルが途中で終わっている"
  set { r with pos := r.pos + n }
  return r.data.extract r.pos (r.pos + n)

/-- 長さ 0 で終わるサブブロックの並びをつなげる -/
private def subBlocks : M ByteArray := do
  let mut out := ByteArray.empty
  repeat
    let n ← byte
    if n == 0 then break
    out := out.append (← take n)
  return out

/-- インターレースされた i 番目の行が、画像の何行目か -/
private def interlacedRows (height : Nat) : Array Nat := Id.run do
  let mut rows := #[]
  for (start, step) in [(0, 8), (4, 8), (2, 4), (1, 2)] do
    let mut y := start
    while y < height do
      rows := rows.push y
      y := y + step
  return rows

private def parse : M Animation := do
  let magic ← take 6
  if magic.data != "GIF89a".toUTF8.data && magic.data != "GIF87a".toUTF8.data then throw "GIF ではない"
  let width ← word
  let height ← word
  let flags ← byte
  let _background ← byte
  let _aspect ← byte
  if width == 0 || height == 0 || width * height > maxPixels then throw "画像の大きさが範囲外"
  let global ← if flags &&& 0x80 != 0 then take (3 <<< ((flags &&& 7) + 1)) else pure .empty
  let mut canvas := ByteArray.mk (Array.replicate (width * height * 4) 0)
  let mut frames : Array Frame := #[]
  let mut loop : Option Nat := none
  -- 直前の Graphic Control Extension の内容。次の画像 1 枚にだけ効く
  let mut delay := 0
  let mut disposal := 0
  let mut transparent : Option Nat := none
  repeat
    match ← byte with
    | 0x3b => break
    | 0x21 =>
      let label ← byte
      let first ← byte
      if first == 0 then continue
      let block ← take first
      let rest ← subBlocks
      if label == 0xf9 && block.size == 4 then
        disposal := (block[0]!.toNat >>> 2) &&& 7
        delay := block[1]!.toNat + 256 * block[2]!.toNat
        transparent := if block[0]! &&& 1 != 0 then some block[3]!.toNat else none
      else if label == 0xff && (block.data == "NETSCAPE2.0".toUTF8.data
          || block.data == "ANIMEXTS1.0".toUTF8.data) && rest.size ≥ 3 && rest[0]! == 1 then
        loop := some (rest[1]!.toNat + 256 * rest[2]!.toNat)
    | 0x2c =>
      let left ← word
      let top ← word
      let w ← word
      let h ← word
      let flags ← byte
      let palette ← if flags &&& 0x80 != 0 then take (3 <<< ((flags &&& 7) + 1)) else pure global
      let minSize ← byte
      let data ← subBlocks
      if w * h > maxPixels || (frames.size + 1) * width * height > maxPixels then
        throw "画像が大きすぎる"
      let pixels ← lzwDecode data minSize (w * h)
      let saved := if disposal == 3 then some canvas else none
      let rows := if flags &&& 0x40 != 0 then interlacedRows h else #[]
      for row in [0:h] do
        let y := top + (if rows.isEmpty then row else rows[row]!)
        for x in [0:w] do
          let index := pixels[row * w + x]!.toNat
          if transparent != some index && left + x < width && y < height then
            if 3 * index + 2 ≥ palette.size then throw "色番号が範囲外"
            let at_ := (y * width + left + x) * 4
            canvas := canvas.set! at_ palette[3 * index]!
            canvas := canvas.set! (at_ + 1) palette[3 * index + 1]!
            canvas := canvas.set! (at_ + 2) palette[3 * index + 2]!
            canvas := canvas.set! (at_ + 3) 255
      frames := frames.push { rgba := canvas, delay }
      if disposal == 2 then
        for y in [top:min (top + h) height] do
          for x in [left:min (left + w) width] do
            for c in [0:4] do
              canvas := canvas.set! ((y * width + x) * 4 + c) 0
      else if let some previous := saved then
        canvas := previous
      delay := 0
      disposal := 0
      transparent := none
    | _ => throw "知らないブロックがある"
  if frames.isEmpty then throw "画像がない"
  return { width, height, frames, loop }

def decode (file : ByteArray) : Except String Animation :=
  (·.1) <$> parse.run { data := file }

/-! ## 減色 -/

/-- 色（0xRRGGBB）と画素数 -/
private abbrev Count := Nat × Nat

private def channel (color c : Nat) : Nat := (color >>> (16 - 8 * c)) &&& 0xff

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

/-- 矩形内の画素を色番号にする。`reserve` なら透明な画素がなくても透過色を作る。`(色表の RGB, 色番号の列, 透過色の番号)` -/
private def index (rgba : ByteArray) (width left top w h : Nat) (reserve : Bool) :
    ByteArray × ByteArray × Option Nat := Id.run do
  let color (x y : Nat) : Option Nat :=
    let i := ((top + y) * width + left + x) * 4
    if rgba[i + 3]! < 128 then none
    else some (rgba[i]!.toNat <<< 16 ||| rgba[i+1]!.toNat <<< 8 ||| rgba[i+2]!.toNat)
  let mut counts : Std.HashMap Nat Nat := {}
  let mut clear := reserve  -- 透過色の番号を必ず確保する
  for y in [0:h] do
    for x in [0:w] do
      match color x y with
      | some c => counts := counts.insert c (counts.getD c 0 + 1)
      | none => clear := true
  let colors := counts.toArray.qsort fun a b => a.1 < b.1
  let limit := if clear then 255 else 256
  let boxes := if colors.size ≤ limit then colors.map (#[·]) else medianCut colors limit
  let mut palette := ByteArray.empty
  let mut table : Std.HashMap Nat Nat := {}
  for i in [0:boxes.size] do
    let box := boxes[i]!
    let total := box.foldl (· + ·.2) 0
    for c in [0:3] do
      let sum := box.foldl (fun s (color, n) => s + channel color c * n) 0
      palette := palette.push ((sum + total / 2) / total).toUInt8
    for (color, _) in box do
      table := table.insert color i
  let transparent := if clear then some boxes.size else none
  if clear then palette := palette.push 0 |>.push 0 |>.push 0
  let mut pixels := ByteArray.emptyWithCapacity (w * h)
  for y in [0:h] do
    for x in [0:w] do
      let i := match color x y with
        | some c => table.getD c 0
        | none => boxes.size
      pixels := pixels.push i.toUInt8
  return (palette, pixels, transparent)

/-! ## 書き出し -/

private def pushWord (b : ByteArray) (v : Nat) : ByteArray :=
  b.push v.toUInt8 |>.push (v >>> 8).toUInt8

/-- 2 枚の画面で違う画素を囲む矩形 `(left, top, width, height)`。同じなら 1 画素 -/
private def changed (a b : ByteArray) (width height : Nat) : Nat × Nat × Nat × Nat := Id.run do
  let mut x0 := width
  let mut y0 := height
  let mut x1 := 0
  let mut y1 := 0
  for y in [0:height] do
    for x in [0:width] do
      let i := (y * width + x) * 4
      if a[i]! != b[i]! || a[i+1]! != b[i+1]! || a[i+2]! != b[i+2]! then
        x0 := min x0 x
        y0 := min y0 y
        x1 := max x1 (x + 1)
        y1 := max y1 (y + 1)
  if x1 == 0 then return (0, 0, 1, 1)
  return (x0, y0, x1 - x0, y1 - y0)

private def opaque_ (rgba : ByteArray) : Bool := Id.run do
  for i in [0:rgba.size / 4] do
    if rgba[4 * i + 3]! < 128 then return false
  return true

def encode (anim : Animation) : Except String ByteArray := do
  let { width, height, frames, loop } := anim
  if width == 0 || height == 0 || width > 65535 || height > 65535
      || width * height * frames.size > maxPixels then throw "画像の大きさが範囲外"
  if frames.isEmpty then throw "フレームがない"
  if frames.any (·.rgba.size != width * height * 4) then throw "画素データの長さが合わない"
  if frames.any (·.delay > 65535) || loop.any (· > 65535) then throw "表示時間か繰り返し回数が範囲外"
  -- 透過があると差分を重ねられないので、毎回全体を描いて消す
  let solid := frames.all (opaque_ ·.rgba)
  let mut out := "GIF89a".toUTF8
  out := pushWord (pushWord out width) height |>.push 0 |>.push 0 |>.push 0
  if let some n := loop then
    out := out.push 0x21 |>.push 0xff |>.push 11 |>.append "NETSCAPE2.0".toUTF8
      |>.push 3 |>.push 1
    out := pushWord out n |>.push 0
  for i in [0:frames.size] do
    let frame := frames[i]!
    let (left, top, w, h) :=
      if solid && i > 0 then changed frames[i-1]!.rgba frame.rgba width height
      else (0, 0, width, height)
    let (palette, pixels, transparent) := index frame.rgba width left top w h (!solid)
    let mut bits := 1
    while 1 <<< bits < palette.size / 3 do
      bits := bits + 1
    let disposal := if solid then 1 else 2
    out := out.push 0x21 |>.push 0xf9 |>.push 4
      |>.push (disposal * 4 + (if transparent.isSome then 1 else 0)).toUInt8
    out := pushWord out frame.delay |>.push (transparent.getD 0).toUInt8 |>.push 0
    out := out.push 0x2c
    out := pushWord (pushWord (pushWord (pushWord out left) top) w) h
    out := out.push (0x80 + bits - 1).toUInt8 |>.append palette
    for _ in [palette.size:3 <<< bits] do
      out := out.push 0
    let minSize := max 2 bits
    out := out.push minSize.toUInt8
    let data := lzwEncode pixels minSize
    let mut p := 0
    while p < data.size do
      let n := min 255 (data.size - p)
      out := out.push n.toUInt8 |>.append (data.extract p (p + n))
      p := p + n
    out := out.push 0
  return out.push 0x3b

end Hlang.Gif
