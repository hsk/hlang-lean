import Hlang.JpegProgressive

/-!
JPEG の読み書きの速い版。`Hlang.Jpeg` と同じ結果を、別の計算のしかたで出す。

元の版は読みやすさと証明のしやすさを優先している。こちらは、画素の計算を固定長の整数で行い、
ビットをまとめて読み書きする。

元の版と同じ結果になることは、まだ証明していない。`test/check_codecs.py` が両方を走らせて比べる。
-/

namespace Hlang.Jpeg.Fast

/-! ## 固定長の整数で読み書きする道具

画素ごとの計算は回数が多いので、添字は `USize`、値は `Int64` で持つ。範囲の外は、読めば 0、書けば何もしない。 -/

theorem usize_lt {i : USize} {n : Nat} (h : i < n.toUSize) : i.toNat < n := by
  have := USize.lt_iff_toNat_lt.mp h
  exact Nat.lt_of_lt_of_le this (by simpa using Nat.mod_le _ _)

@[inline] def get8 (b : ByteArray) (i : USize) : UInt8 :=
  if h : i < b.size.toUSize then b.uget i (usize_lt h) else 0

@[inline] def set8 (b : ByteArray) (i : USize) (v : UInt8) : ByteArray :=
  if h : i < b.size.toUSize then b.uset i v (usize_lt h) else b

@[inline] def getInt (a : Array Int) (i : USize) : Int64 :=
  if h : i < a.size.toUSize then (a.uget i (usize_lt h)).toInt64 else 0

@[inline] def setInt (a : Array Int) (i : USize) (v : Int64) : Array Int :=
  if h : i < a.size.toUSize then a.uset i v.toInt (usize_lt h) else a

@[inline] def pixel (b : ByteArray) (i : USize) : Int64 := (get8 b i).toUInt64.toInt64

@[inline] def clamp8 (v : Int64) : UInt8 := if v < 0 then 0 else if 255 < v then 255 else v.toUInt64.toUInt8

/-- 0 が `n` 個以上 -/
def zerosFrom : (fuel n : Nat) → ByteArray → ByteArray
  | 0, _, b => b
  | fuel + 1, n, b => if n ≤ b.size then b else zerosFrom fuel n (b ++ b)

/-- 0 が `n` 個 -/
def zeros (n : Nat) : ByteArray := (zerosFrom 64 n ⟨#[0, 0, 0, 0, 0, 0, 0, 0]⟩).extract 0 n

/-! ## DCT

libjpeg の `jfdctint.c` と `jidctint.c`（Loeffler、Ligtenberg、Moschytz の方法）と同じ計算。
定数は 2^13 倍。結果は、順変換が 8 倍、逆変換が等倍。 -/

/-- 8 個の順変換。偶数番目の 0 と 4 は等倍、ほかは 2^13 倍で `k` に渡す -/
@[inline] def fdct1 {α : Type} (x0 x1 x2 x3 x4 x5 x6 x7 : Int64)
    (k : Int64 → Int64 → Int64 → Int64 → Int64 → Int64 → Int64 → Int64 → α) : α :=
  let t0 := x0 + x7; let t7 := x0 - x7
  let t1 := x1 + x6; let t6 := x1 - x6
  let t2 := x2 + x5; let t5 := x2 - x5
  let t3 := x3 + x4; let t4 := x3 - x4
  let t10 := t0 + t3; let t13 := t0 - t3
  let t11 := t1 + t2; let t12 := t1 - t2
  let z := (t12 + t13) * 4433
  let z5 := (t4 + t6 + t5 + t7) * 9633
  let z1 := (t4 + t7) * 7373
  let z2 := (t5 + t6) * 20995
  let z3 := z5 - (t4 + t6) * 16069
  let z4 := z5 - (t5 + t7) * 3196
  k (t10 + t11) (t7 * 12299 - z1 + z4) (z + t13 * 6270) (t6 * 25172 - z2 + z3)
    (t10 - t11) (t5 * 16819 - z2 + z4) (z - t12 * 15137) (t4 * 2446 - z1 + z3)

/-- 8 個の逆変換。2^13 倍で `k` に渡す -/
@[inline] def idct1 {α : Type} (x0 x1 x2 x3 x4 x5 x6 x7 : Int64)
    (k : Int64 → Int64 → Int64 → Int64 → Int64 → Int64 → Int64 → Int64 → α) : α :=
  let z := (x2 + x6) * 4433
  let t2 := z - x6 * 15137
  let t3 := z + x2 * 6270
  let t0 := (x0 + x4) * 8192
  let t1 := (x0 - x4) * 8192
  let e0 := t0 + t3; let e3 := t0 - t3
  let e1 := t1 + t2; let e2 := t1 - t2
  let z5 := (x7 + x3 + x5 + x1) * 9633
  let z1 := (x7 + x1) * 7373
  let z2 := (x5 + x3) * 20995
  let z3 := z5 - (x7 + x3) * 16069
  let z4 := z5 - (x5 + x1) * 3196
  let o3 := x7 * 2446 - z1 + z3
  let o2 := x5 * 16819 - z2 + z4
  let o1 := x3 * 25172 - z2 + z3
  let o0 := x1 * 12299 - z1 + z4
  k (e0 + o0) (e1 + o1) (e2 + o2) (e3 + o3) (e3 - o3) (e2 - o2) (e1 - o1) (e0 - o0)

/-! ## 係数から画素へ -/

/-- 1 成分の画素の面。`stride` は 1 行のバイト数、`width` と `height` は意味のある範囲 -/
structure Plane where
  data : ByteArray
  stride : Nat
  width : Nat
  height : Nat

/-- `k` 番目から `n` 個が全部 0 か -/
def allZero (block : Array Int) : (n : Nat) → (k : USize) → Bool
  | 0, _ => true
  | n + 1, k => if getInt block k = 0 then allZero block n (k + 1) else false

/-- 量子化を戻して、行ごとの並びにする -/
def dequant (block : Array Int) (quant : Array Nat) : (n k : Nat) → Array Int → Array Int
  | 0, _, d => d
  | n + 1, k, d => dequant block quant n (k + 1) (d.set! zigzag[k]! (block[k]! * quant[k]!))

/-- 列ごとの逆変換。`n` は残りの列の数 -/
def idctColumns : (n : Nat) → (c : USize) → Array Int → Array Int
  | 0, _, d => d
  | n + 1, c, d =>
    let r (v : Int64) := (v + 1024) >>> 11
    idctColumns n (c + 1) <|
      idct1 (getInt d c) (getInt d (c + 8)) (getInt d (c + 16)) (getInt d (c + 24)) (getInt d (c + 32))
        (getInt d (c + 40)) (getInt d (c + 48)) (getInt d (c + 56)) fun a0 a1 a2 a3 a4 a5 a6 a7 =>
      setInt (setInt (setInt (setInt (setInt (setInt (setInt (setInt d c (r a0)) (c + 8) (r a1))
        (c + 16) (r a2)) (c + 24) (r a3)) (c + 32) (r a4)) (c + 40) (r a5)) (c + 48) (r a6)) (c + 56) (r a7)

/-- 行ごとの逆変換をして、画素を `o` から書く -/
def idctRows (d : Array Int) (stride : USize) : (n : Nat) → (i o : USize) → ByteArray → ByteArray
  | 0, _, _, out => out
  | n + 1, i, o, out =>
    -- 128 を足すのも一緒にする
    let r (v : Int64) := clamp8 ((v + 33685504) >>> 18)
    idctRows d stride n (i + 8) (o + stride) <|
      idct1 (getInt d i) (getInt d (i + 1)) (getInt d (i + 2)) (getInt d (i + 3)) (getInt d (i + 4))
        (getInt d (i + 5)) (getInt d (i + 6)) (getInt d (i + 7)) fun a0 a1 a2 a3 a4 a5 a6 a7 =>
      set8 (set8 (set8 (set8 (set8 (set8 (set8 (set8 out o (r a0)) (o + 1) (r a1)) (o + 2) (r a2))
        (o + 3) (r a3)) (o + 4) (r a4)) (o + 5) (r a5)) (o + 6) (r a6)) (o + 7) (r a7)

/-- 8 画素の行を `n` 行、同じ値で埋める -/
def fillRows (stride : USize) (v : UInt8) : (n : Nat) → (o : USize) → ByteArray → ByteArray
  | 0, _, out => out
  | n + 1, o, out => fillRows stride v n (o + stride) <|
    set8 (set8 (set8 (set8 (set8 (set8 (set8 (set8 out o v) (o + 1) v) (o + 2) v) (o + 3) v) (o + 4) v)
      (o + 5) v) (o + 6) v) (o + 7) v

/-- 1 つの成分を画素に戻す。`offset` は MCU の中でこの成分が始まる番号、`per` は 1 つの MCU のブロック数 -/
def renderPlane (c : Coeffs) (comp : Component) (offset per : Nat) : Plane := Id.run do
  let (across, down) := mcuCount c.width c.height c.comps
  let stride := across * comp.h * 8
  let step := stride.toUSize
  let mut data := zeros (stride * (down * comp.v * 8))
  let mut work : Array Int := Array.replicate 64 0
  for my in [0:down] do
    for mx in [0:across] do
      for j in [0:comp.v] do
        for i in [0:comp.h] do
          let block := c.blocks[(my * across + mx) * per + offset + j * comp.h + i]!
          let start := ((my * comp.v + j) * 8 * stride + (mx * comp.h + i) * 8).toUSize
          if allZero block 63 1 then
            -- DC だけなら、全部の画素が同じ値
            data := fillRows step (clamp8 ((getInt block 0 * comp.quant[0]!.toInt64 + 1028) >>> 3)) 8 start data
          else
            work := idctColumns 8 0 (dequant block comp.quant 64 0 work)
            data := idctRows work step 8 0 start data
  return { data, stride,
           width := ceilDiv (c.width * comp.h) (maxOf (·.h) c.comps),
           height := ceilDiv (c.height * comp.v) (maxOf (·.v) c.comps) }

/-! ### 間引いた成分を元の大きさにする

半分に間引いた成分は、近い画素 3、遠い画素 1 の重みで補間する。端では自分を隣とみなす。 -/

/-- 縦の重みを付けた、列 `i` の値。`near` と `far` は行の先頭 -/
@[inline] def column (b : ByteArray) (near far : USize) (i : USize) : UInt32 :=
  3 * (get8 b (near + i)).toUInt32 + (get8 b (far + i)).toUInt32

/-- 横を 2 倍にする。`before` と `this` は、1 つ前と今の列の値 -/
def doubleRow (b : ByteArray) (near far : USize) :
    (n : Nat) → (i o : USize) → (before this : UInt32) → ByteArray → ByteArray
  | 0, _, _, _, _, out => out
  | n + 1, i, o, before, this, out =>
    let next := if n = 0 then this else column b near far (i + 1)
    doubleRow b near far n (i + 1) (o + 2) this next <|
      set8 (set8 out o ((3 * this + before + 8) >>> 4).toUInt8) (o + 1) ((3 * this + next + 7) >>> 4).toUInt8

/-- 縦は間引いていないときの、横を 2 倍にする 1 行 -/
def doubleRowOnly (b : ByteArray) (near : USize) :
    (n : Nat) → (i o : USize) → (before this : UInt32) → ByteArray → ByteArray
  | 0, _, _, _, _, out => out
  | n + 1, i, o, before, this, out =>
    let next := if n = 0 then this else (get8 b (near + i + 1)).toUInt32
    doubleRowOnly b near n (i + 1) (o + 2) this next <|
      set8 (set8 out o ((3 * this + before + 1) >>> 2).toUInt8) (o + 1) ((3 * this + next + 2) >>> 2).toUInt8

/-- 縦だけ 2 倍にするときの 1 行 -/
def blendRow (b : ByteArray) (near far : USize) (bias : UInt32) :
    (n : Nat) → (i o : USize) → ByteArray → ByteArray
  | 0, _, _, out => out
  | n + 1, i, o, out => blendRow b near far bias n (i + 1) (o + 1)
      (set8 out o ((column b near far i + bias) >>> 2).toUInt8)

/-- ほかの比では、同じ画素を並べる -/
def repeatRow (p : Plane) (h hmax row : Nat) : (n x : Nat) → ByteArray → ByteArray
  | 0, _, out => out
  | n + 1, x, out => repeatRow p h hmax row n (x + 1) (out.push p.data[row + x * h / hmax]!)

/-- 画像の大きさの面にする -/
def Plane.upsample (p : Plane) (comp : Component) (hmax vmax width height : Nat) : Plane := Id.run do
  let halfH := hmax = 2 * comp.h ∧ 2 < p.width
  let halfV := vmax = 2 * comp.v
  if hmax = comp.h ∧ vmax = comp.v then return p
  else if halfH ∧ (vmax = comp.v ∨ halfV) then
    let stride := 2 * p.width
    let mut out := zeros (stride * height)
    for y in [0:height] do
      let near := ((if halfV then y / 2 else y) * p.stride).toUSize
      let o := (y * stride).toUSize
      if halfV then
        let far := (neighbor y p.height * p.stride).toUSize
        let first := column p.data near far 0
        out := doubleRow p.data near far p.width 0 o first first out
      else
        let first := (get8 p.data near).toUInt32
        out := doubleRowOnly p.data near p.width 0 o first first out
    return ⟨out, stride, width, height⟩
  else if hmax = comp.h ∧ halfV then
    let mut out := zeros (width * height)
    for y in [0:height] do
      out := blendRow p.data (y / 2 * p.stride).toUSize (neighbor y p.height * p.stride).toUSize
        (1 + y % 2).toUInt32 width 0 (y * width).toUSize out
    return ⟨out, width, width, height⟩
  else
    let mut out := ByteArray.emptyWithCapacity (width * height)
    for y in [0:height] do
      out := repeatRow p comp.h hmax (y * comp.v / vmax * p.stride) width 0 out
    return ⟨out, width, width, height⟩

/-- 1 行を Y, Cb, Cr から RGBA にする -/
def yccRow (a b c : ByteArray) : (n : Nat) → (i j k o : USize) → ByteArray → ByteArray
  | 0, _, _, _, _, out => out
  | n + 1, i, j, k, o, out =>
    let l := pixel a i
    let cb := pixel b j - 128
    let cr := pixel c k - 128
    yccRow a b c n (i + 1) (j + 1) (k + 1) (o + 4) <|
      set8 (set8 (set8 (set8 out o (clamp8 (l + ((91881 * cr + 32768) >>> 16))))
        (o + 1) (clamp8 (l + ((32768 - 22554 * cb - 46802 * cr) >>> 16))))
        (o + 2) (clamp8 (l + ((116130 * cb + 32768) >>> 16)))) (o + 3) 255

/-- 1 行の R, G, B をそのまま並べる -/
def rgbRow (a b c : ByteArray) : (n : Nat) → (i j k o : USize) → ByteArray → ByteArray
  | 0, _, _, _, _, out => out
  | n + 1, i, j, k, o, out => rgbRow a b c n (i + 1) (j + 1) (k + 1) (o + 4) <|
      set8 (set8 (set8 (set8 out o (get8 a i)) (o + 1) (get8 b j)) (o + 2) (get8 c k)) (o + 3) 255

/-- 係数から画像を作る。A は 255 -/
def render (c : Coeffs) : Image := Id.run do
  let hmax := maxOf (·.h) c.comps
  let vmax := maxOf (·.v) c.comps
  let per := (c.comps.map fun k => k.h * k.v).sum
  let mut planes : Array Plane := #[]
  let mut offset := 0
  for comp in c.comps do
    planes := planes.push ((renderPlane c comp offset per).upsample comp hmax vmax c.width c.height)
    offset := offset + comp.h * comp.v
  let mut rgba := zeros (c.width * c.height * 4)
  -- 成分が 1 つなら、グレー
  let ps? := match planes with
    | #[a, b, d] => some (a, b, d, !c.rgb)
    | #[a] => some (a, a, a, false)
    | _ => none
  if let some (a, b, d, ycc) := ps? then
    for y in [0:c.height] do
      let i := (y * a.stride).toUSize
      let j := (y * b.stride).toUSize
      let k := (y * d.stride).toUSize
      let o := (y * c.width * 4).toUSize
      rgba := if ycc then yccRow a.data b.data d.data c.width i j k o rgba
        else rgbRow a.data b.data d.data c.width i j k o rgba
  return { width := c.width, height := c.height, rgba }

/-! ## 画素から係数へ -/

/-- 8 倍の係数 `v` を `q` で量子化する。`roundDiv v (8 * q)` と同じ（`quantOne_eq`）。
ほとんどの係数は 0 になるので、割り算の前に見分ける -/
@[inline] def quantOne (v : Int) (q : Nat) : Int := if v.natAbs < 4 * q then 0 else roundDiv v (8 * q)

/-- 変換した係数（8 倍）を量子化して、ジグザグ順に並べる。AC の `k` 番目から `n` 個 -/
def quantizeAc (quant : Array Nat) (d : Array Int) : (n k : Nat) → Array Int → Array Int
  | 0, _, out => out
  | n + 1, k, out =>
    let v := d[zigzag[k]!]!
    let q := quant[k]!
    -- ほとんどはここで 0 に決まる
    if v.natAbs < 4 * q then quantizeAc quant d n (k + 1) (out.push 0)
    else quantizeAc quant d n (k + 1) (out.push (clampInt (-1023) 1023 (roundDiv v (8 * q))))

def quantize (quant : Array Nat) (d : Array Int) : Array Int :=
  quantizeAc quant d 63 1
    ((Array.emptyWithCapacity 64).push (clampInt (-1024) 1023 (quantOne d[0]! quant[0]!)))

/-- 行ごとの順変換。`i` は画素の位置 -/
def fdctRows (b : ByteArray) (stride : USize) : (n : Nat) → (i : USize) → Array Int → Array Int
  | 0, _, d => d
  | n + 1, i, d =>
    let r (v : Int64) := ((v + 1024) >>> 11).toInt
    fdctRows b stride n (i + stride) <|
      fdct1 (pixel b i) (pixel b (i + 1)) (pixel b (i + 2)) (pixel b (i + 3)) (pixel b (i + 4))
        (pixel b (i + 5)) (pixel b (i + 6)) (pixel b (i + 7)) fun a0 a1 a2 a3 a4 a5 a6 a7 =>
      -- 画素から 128 を引くのは、a0 だけに効く
      ((((((((d.push ((a0 - 1024) * 4).toInt).push (r a1)).push (r a2)).push (r a3)).push
        (a4 * 4).toInt).push (r a5)).push (r a6)).push (r a7))

/-- 列ごとの順変換 -/
def fdctColumns : (n : Nat) → (c : USize) → Array Int → Array Int
  | 0, _, d => d
  | n + 1, c, d =>
    let r (v : Int64) := (v + 16384) >>> 15
    fdctColumns n (c + 1) <|
      fdct1 (getInt d c) (getInt d (c + 8)) (getInt d (c + 16)) (getInt d (c + 24)) (getInt d (c + 32))
        (getInt d (c + 40)) (getInt d (c + 48)) (getInt d (c + 56)) fun a0 a1 a2 a3 a4 a5 a6 a7 =>
      setInt (setInt (setInt (setInt (setInt (setInt (setInt (setInt d c ((a0 + 2) >>> 2)) (c + 8) (r a1))
        (c + 16) (r a2)) (c + 24) (r a3)) (c + 32) ((a4 + 2) >>> 2)) (c + 40) (r a5)) (c + 48) (r a6))
        (c + 56) (r a7)

/-- ブロック (bx, by_) の係数 -/
def analyzeBlock (p : Plane) (quant : Array Nat) (bx by_ : Nat) : Array Int :=
  quantize quant (fdctColumns 8 0
    (fdctRows p.data p.stride.toUSize 8 (8 * by_ * p.stride + 8 * bx).toUSize (Array.emptyWithCapacity 64)))

/-- 1 行の RGBA の、重みを付けた和を書く -/
def weighRow (rgba : ByteArray) (r g b bias : Int64) : (n : Nat) → (i o : USize) → ByteArray → ByteArray
  | 0, _, _, out => out
  | n + 1, i, o, out => weighRow rgba r g b bias n (i + 4) (o + 1) <|
      set8 out o (clamp8 ((r * pixel rgba i + g * pixel rgba (i + 1) + b * pixel rgba (i + 2) + bias) >>> 16))

/-- `o` から `n` 個を `v` で埋める -/
def fillRow (v : UInt8) : (n : Nat) → (o : USize) → ByteArray → ByteArray
  | 0, _, out => out
  | n + 1, o, out => fillRow v n (o + 1) (set8 out o v)

/-- 画像の RGB の重み付きの和を、`stride` × `rows` の面にする。画像の外は、端の画素を延ばす -/
def weighPlane (img : Image) (stride rows : Nat) (r g b bias : Int64) : Plane := Id.run do
  let mut out := zeros (stride * rows)
  for y in [0:img.height] do
    let o := y * stride
    out := weighRow img.rgba r g b bias img.width (4 * y * img.width).toUSize o.toUSize out
    out := fillRow (get8 out (o + img.width - 1).toUSize) (stride - img.width) (o + img.width).toUSize out
  for y in [img.height:rows] do
    out := out.copySlice ((img.height - 1) * stride) out (y * stride) stride
  return ⟨out, stride, img.width, img.height⟩

/-- 1 行を半分にする。4 画素の平均で、端数の足し方は列ごとに 1 と 2 を交互にする -/
def halveRow (b : ByteArray) (stride : USize) : (n : Nat) → (i o : USize) → (bias : UInt32) → ByteArray → ByteArray
  | 0, _, _, _, out => out
  | n + 1, i, o, bias, out => halveRow b stride n (i + 2) (o + 1) (3 - bias) <|
      set8 out o (((get8 b i).toUInt32 + (get8 b (i + 1)).toUInt32 + (get8 b (i + stride)).toUInt32 +
        (get8 b (i + stride + 1)).toUInt32 + bias) >>> 2).toUInt8

/-- 縦横を半分にする。画像の下は、libjpeg に合わせて、半分にした後の最後の行を延ばす -/
def Plane.halved (p : Plane) (rows : Nat) : Plane := Id.run do
  let stride := p.stride / 2
  let mut out := zeros (stride * (rows / 2))
  let height := (p.height + 1) / 2
  for y in [0:height] do
    out := halveRow p.data p.stride.toUSize stride (2 * y * p.stride).toUSize (y * stride).toUSize 1 out
  for y in [height:rows / 2] do
    out := out.copySlice ((height - 1) * stride) out (y * stride) stride
  return ⟨out, stride, (p.width + 1) / 2, height⟩

/-- Y, Cb, Cr の面。大きさは MCU の倍数にそろえ、`subsample` なら Cb と Cr を半分にする -/
def toYcc (img : Image) (subsample : Bool) : Plane × Plane × Plane :=
  let size := if subsample then 16 else 8
  let stride := ceilDiv img.width size * size
  let rows := ceilDiv img.height size * size
  let ys := weighPlane img stride rows 19595 38470 7471 32768
  let cbs := weighPlane img stride rows (-11059) (-21709) 32768 8421375
  let crs := weighPlane img stride rows 32768 (-27439) (-5329) 8421375
  if subsample then (ys, cbs.halved rows, crs.halved rows) else (ys, cbs, crs)

/-- MCU (mx, my) のブロックを足す -/
def pushMcu (subsample : Bool) (ys cbs crs : Plane) (luma chroma : Array Nat) (mx my : Nat)
    (out : Array (Array Int)) : Array (Array Int) :=
  if subsample then
    let inside (bx by_ : Nat) (prev : Array Int) :=
      if 8 * bx < ys.width ∧ 8 * by_ < ys.height then analyzeBlock ys luma bx by_ else dummyBlock prev
    let y0 := analyzeBlock ys luma (2 * mx) (2 * my)
    let y1 := inside (2 * mx + 1) (2 * my) y0
    let y2 := inside (2 * mx) (2 * my + 1) y1
    let y3 := inside (2 * mx + 1) (2 * my + 1) y2
    ((((((out.push y0).push y1).push y2).push y3).push (analyzeBlock cbs chroma mx my)).push
      (analyzeBlock crs chroma mx my))
  else
    ((out.push (analyzeBlock ys luma mx my)).push (analyzeBlock cbs chroma mx my)).push
      (analyzeBlock crs chroma mx my)

def pushMcus (subsample : Bool) (ys cbs crs : Plane) (luma chroma : Array Nat) (across : Nat) :
    (n m : Nat) → Array (Array Int) → Array (Array Int)
  | 0, _, out => out
  | n + 1, m, out => pushMcus subsample ys cbs crs luma chroma across n (m + 1)
      (pushMcu subsample ys cbs crs luma chroma (m % across) (m / across) out)

/-- 画像を量子化した係数にする -/
def analyze (img : Image) (quality : Nat) (subsample : Bool) : Coeffs :=
  let luma := scaleQuant quality lumaQuant
  let chroma := scaleQuant quality chromaQuant
  let s := if subsample then 2 else 1
  let comps := [⟨s, s, luma⟩, ⟨1, 1, chroma⟩, ⟨1, 1, chroma⟩]
  let (across, down) := mcuCount img.width img.height comps
  let (ys, cbs, crs) := toYcc img subsample
  { width := img.width, height := img.height, comps, rgb := false,
    blocks := pushMcus subsample ys cbs crs luma chroma across (across * down) 0
      (Array.emptyWithCapacity (across * down * (s * s + 2))) }

/-! ## ビットをまとめて書く

`acc` の下位 `n` ビット（8 未満）が、まだバイトになっていない分。上のビットには前のごみが残っている。 -/

structure Out where
  out : ByteArray
  acc : UInt64
  n : UInt64

/-- 上から 8 ビットずつ書く。`ff` の後ろには 0 を足す。`n` は残りのビットの数 -/
def pushBytes (acc : UInt64) : (fuel : Nat) → (n : UInt64) → ByteArray → ByteArray
  | 0, _, out => out
  | fuel + 1, n, out =>
    if n < 8 then out
    else
      let x := (acc >>> (n - 8)).toUInt8
      let out := out.push x
      pushBytes acc fuel (n - 8) (if x = 0xff then out.push 0 else out)

/-- `len` ビットの `code` を書く。`len` は 40 以下 -/
@[inline] def Out.put (w : Out) (code len : UInt64) : Out :=
  let acc := (w.acc <<< len) ||| code
  let n := w.n + len
  ⟨pushBytes acc 6 n w.out, acc, n &&& 7⟩

/-- 1 のビットを足して、バイトの境目にそろえる -/
def Out.finish (w : Out) : ByteArray :=
  let pad := (8 - w.n) &&& 7
  (w.put ((1 <<< pad) - 1) pad).out

/-- 記号ごとの、長さ + 32 × 符号 -/
def codeTable (h : Huff) : Array Nat :=
  h.codes.foldl (fun t (len, code, sym) =>
    -- 同じ記号が 2 回あれば、先のものを使う
    if t[sym.toNat]! = 0 then t.set! sym.toNat (len + 32 * code) else t) (Array.replicate 256 0)

@[inline] def codeOf (t : Array Nat) (sym : UInt64) : UInt64 :=
  let i := sym.toUSize
  if h : i < t.size.toUSize then (t.uget i (usize_lt h)).toUInt64 else 0

/-- 絶対値のビット数 -/
@[inline] def bitSize (v : Int64) : UInt64 :=
  if v = 0 then 0 else (if v < 0 then -v else v).toUInt64.log2 + 1

/-- 記号と、続く値のビットを一度に書く -/
@[inline] def Out.symbol (w : Out) (t : Array Nat) (run : UInt64) (v : Int64) : Out :=
  let s := bitSize v
  let c := codeOf t (run * 16 + s)
  let bits := (if v < 0 then v - 1 else v).toUInt64 &&& ((1 <<< s) - 1)
  w.put (((c >>> 5) <<< s) ||| bits) ((c &&& 31) + s)

/-- 0 が 16 個以上なら、`f0` で送る -/
def putZeros (t : Array Nat) : (fuel : Nat) → (run : UInt64) → Out → Out
  | 0, _, w => w
  | fuel + 1, run, w =>
    if run < 16 then w
    else let c := codeOf t 0xf0; putZeros t fuel (run - 16) (w.put (c >>> 5) (c &&& 31))

def putAc (t : Array Nat) (block : Array Int) : (n : Nat) → (k : USize) → (run : UInt64) → Out → Out
  | 0, _, run, w => if run = 0 then w else let c := codeOf t 0; w.put (c >>> 5) (c &&& 31)
  | n + 1, k, run, w =>
    let v := getInt block k
    if v = 0 then putAc t block n (k + 1) (run + 1) w
    else putAc t block n (k + 1) 0 ((if run < 16 then w else putZeros t 4 run w).symbol t (run &&& 15) v)

/-- 1 つの MCU -/
def putMcu (blocks : Array (Array Int)) : List (Slot (Array Nat)) → (i : Nat) → (preds : Array Int) → Out →
    Array Int × Out
  | [], _, preds, w => (preds, w)
  | s :: slots, i, preds, w =>
    let block := blocks[i]!
    let dc := block[0]!
    putMcu blocks slots (i + 1) (preds.set! s.comp dc)
      (putAc s.ac block 63 1 0 (w.symbol s.dc 0 (dc - preds[s.comp]!).toInt64))

def putMcus (blocks : Array (Array Int)) (slots : List (Slot (Array Nat))) (per : Nat) :
    (n i : Nat) → (preds : Array Int) → Out → Out
  | 0, _, _, w => w
  | n + 1, i, preds, w =>
    let (preds, w) := putMcu blocks slots i preds w
    putMcus blocks slots per n (i + per) preds w

def lumaDcCodes : Array Nat := codeTable lumaDc
def lumaAcCodes : Array Nat := codeTable lumaAc
def chromaDcCodes : Array Nat := codeTable chromaDc
def chromaAcCodes : Array Nat := codeTable chromaAc

/-- `Jpeg.write` と同じファイル -/
def write (c : Coeffs) : ByteArray :=
  match c.comps with
  | [y, cb, cr] =>
    let (across, down) := mcuCount c.width c.height c.comps
    let slots := layout [(y, lumaDcCodes, lumaAcCodes), (cb, chromaDcCodes, chromaAcCodes),
      (cr, chromaDcCodes, chromaAcCodes)]
    let head : ByteArray := ⟨(header c.width c.height y.h y.quant cb.quant).toArray⟩
    let w := putMcus c.blocks slots slots.length (across * down) 0 #[0, 0, 0] ⟨head, 0, 0⟩
    w.finish ++ ⟨#[0xff, 0xd9]⟩
  | _ => .empty

/-! ## プログレッシブの書き出し

記号の並べ方は `Hlang.JpegProgressive` と同じ。1 つの記号のまとめ方（`pack`）も同じ。 -/

@[inline] def packed (table sym len value : UInt64) : Nat :=
  (value ||| (len <<< 16) ||| (sym <<< 21) ||| (table <<< 30)).toNat

@[inline] def packedValue (table run : UInt64) (v : Int64) : Nat :=
  let s := bitSize v
  packed table (run * 16 + s) s ((if v < 0 then v - 1 else v).toUInt64 &&& ((1 <<< s) - 1))

/-- 0 に向けて切り捨てた絶対値 -/
@[inline] def magnitude (v al : Int64) : Int64 := (if v < 0 then -v else v) >>> al

def pushEob (out : Array Nat) (table eob : UInt64) (pending : Array Nat) : Array Nat :=
  if eob = 0 then out
  else
    let run := eob.log2
    let out := out.push (packed table (run * 16) run (eob - (1 <<< run)))
    if pending.isEmpty then out else out ++ pending

def pushZeroRuns (table : UInt64) : (fuel : Nat) → (run : UInt64) → Array Nat → Array Nat
  | 0, _, out => out
  | fuel + 1, run, out => if run < 16 then out else pushZeroRuns table fuel (run - 16) (out.push (packed table 0xf0 0 0))

/-- 1 回目の DC。負の数も下へ切り捨てる -/
def firstDc (al : Int64) (blocks : Array (Array Int)) :
    List (Nat × Slot Huff) → (preds : Array Int) → Array Nat → Array Nat
  | [], _, out => out
  | (i, s) :: order, preds, out =>
    let v := getInt blocks[i]! 0 >>> al
    let c := s.comp.toUSize
    firstDc al blocks order (setInt preds c v)
      (out.push (packedValue (if s.comp = 0 then 0 else 1) 0 (v - getInt preds c)))

def refineDc (al : Int64) (blocks : Array (Array Int)) (order : List (Nat × Slot Huff)) : Array Nat :=
  order.foldl (fun out (i, _) => out.push (packed 0 256 1 ((getInt blocks[i]! 0 >>> al) &&& 1).toUInt64)) #[]

/-- 1 回目の AC の 1 ブロック。(列, 続く空のブロックの数) -/
def firstBlock (table : UInt64) (al : Int64) (block : Array Int) :
    (n : Nat) → (k : USize) → (run eob : UInt64) → Array Nat → Array Nat × UInt64
  | 0, _, run, eob, out =>
    if run = 0 then (out, eob)
    else if eob = 0x7ffe then (pushEob out table 0x7fff #[], 0)
    else (out, eob + 1)
  | n + 1, k, run, eob, out =>
    let v := getInt block k
    let m := magnitude v al
    if m = 0 then firstBlock table al block n (k + 1) (run + 1) eob out
    else
      let out := if eob = 0 then out else pushEob out table eob #[]
      let out := if run < 16 then out else pushZeroRuns table 4 run out
      firstBlock table al block n (k + 1) 0 0 (out.push (packedValue table (run &&& 15) (if v < 0 then -m else m)))

def firstItems (table : UInt64) (al : Int64) (n : Nat) (ss : USize) (blocks : Array (Array Int)) :
    List (Nat × Slot Huff) → (eob : UInt64) → Array Nat → Array Nat
  | [], eob, out => pushEob out table eob #[]
  | (i, _) :: order, eob, out =>
    let (out, eob) := firstBlock table al blocks[i]! n ss 0 eob out
    firstItems table al n ss blocks order eob out

/-- 初めて 0 でなくなる最後の係数の番号。なければ 0 -/
def lastNew (al : Int64) (block : Array Int) : (n : Nat) → (k last : USize) → USize
  | 0, _, last => last
  | n + 1, k, last => lastNew al block n (k + 1) (if magnitude (getInt block k) al = 1 then k else last)

structure Refining where
  out : Array Nat
  /-- 続いているブロックで足すビット -/
  pending : Array Nat
  eob : UInt64

/-- 2 回目からの AC の 1 ブロック。`fix` は、このブロックでまだ書いていない足すビット -/
def refineBlock (table : UInt64) (al : Int64) (block : Array Int) (last : USize) :
    (n : Nat) → (k : USize) → (run eob : UInt64) → (pending fix out : Array Nat) → Refining
  | 0, _, run, eob, pending, fix, out =>
    if run = 0 ∧ fix.isEmpty then ⟨out, pending, eob⟩
    else
      let pending := if fix.isEmpty then pending else pending ++ fix
      if eob = 0x7ffe ∨ 937 < pending.size then ⟨pushEob out table (eob + 1) pending, #[], 0⟩
      else ⟨out, pending, eob + 1⟩
  | n + 1, k, run, eob, pending, fix, out =>
    let v := getInt block k
    let m := magnitude v al
    if m = 0 then refineBlock table al block last n (k + 1) (run + 1) eob pending fix out
    else if 15 < run ∧ k ≤ last then
      let out := pushEob out table eob pending
      let out := pushZeroRuns table 4 (run - 16) (out.push (packed table 0xf0 0 0) ++ fix)
      if 1 < m then
        refineBlock table al block last n (k + 1) (run &&& 15) 0 #[] #[packed 0 256 1 (m &&& 1).toUInt64] out
      else
        refineBlock table al block last n (k + 1) 0 0 #[] #[]
          (out.push (packed table ((run &&& 15) * 16 + 1) 1 (if v < 0 then 0 else 1)))
    else if 1 < m then
      refineBlock table al block last n (k + 1) run eob pending (fix.push (packed 0 256 1 (m &&& 1).toUInt64)) out
    else
      let out := if eob = 0 then out else pushEob out table eob pending
      let out := out.push (packed table (run * 16 + 1) 1 (if v < 0 then 0 else 1))
      refineBlock table al block last n (k + 1) 0 0 #[] #[] (if fix.isEmpty then out else out ++ fix)

def refineItems (table : UInt64) (al : Int64) (n : Nat) (ss : USize) (blocks : Array (Array Int)) :
    List (Nat × Slot Huff) → Refining → Array Nat
  | [], r => pushEob r.out table r.eob r.pending
  | (i, _) :: order, r =>
    let block := blocks[i]!
    let ⟨out, pending, eob⟩ := r
    refineItems table al n ss blocks order
      (refineBlock table al block (lastNew al block n ss 0) n ss 0 eob pending #[] out)

/-- 記号の列をビットにして `w` に足す -/
def putItems (t0 t1 : Array Nat) (items : Array Nat) (w : Out) : Out :=
  items.foldl (fun (w : Out) (item : Nat) =>
    let x : UInt64 := item.toUInt64
    let sym := (x >>> 21) &&& 511
    let len := (x >>> 16) &&& 31
    let value := x &&& 0xffff
    if sym = 256 then w.put value len
    else
      let c := if x >>> 30 = 0 then codeOf t0 sym else codeOf t1 sym
      w.put (((c >>> 5) <<< len) ||| value) ((c &&& 31) + len)) w

/-- 走査 1 回ぶんを `file` に足す。`Jpeg.scanBytes` と同じ -/
def putScan (blocks : Array (Array Int)) (g : Grid) (comps : List ScanComp) (file : ByteArray)
    (s : ScanSpec) : ByteArray :=
  let order := scanOrder g (s.comps.filterMap (comps[·]?))
  let table := min (s.comps.headD 0) 1
  let dc := s.ss = 0
  let n := s.se + 1 - s.ss
  let al := s.al.toInt64
  let items :=
    if dc then if s.ah = 0 then firstDc al blocks order #[0, 0, 0] #[] else refineDc al blocks order
    else if s.ah = 0 then firstItems table.toUInt64 al n s.ss.toUSize blocks order 0 #[]
    else refineItems table.toUInt64 al n s.ss.toUSize blocks order ⟨#[], #[], 0⟩
  let used := if dc then (if s.ah = 0 then [0, 1] else []) else [table]
  let huffs := used.map fun t => (t, optimalHuff (countSymbols items t))
  let codes (t : Nat) : Array Nat := match huffs.lookup t with
    | some h => codeTable h
    | none => #[]
  let head := huffs.flatMap (fun (t, h) => segment 0xc4 (huffBody (if dc then t else 16 + t).toUInt8 h)) ++
    segment 0xda (s.comps.length.toUInt8 ::
      (s.comps.flatMap (fun c =>
        let t := min c 1
        [(c + 1).toUInt8, (if dc then (if s.ah = 0 then 16 * t else 0) else t).toUInt8]) ++
      [s.ss.toUInt8, s.se.toUInt8, (16 * s.ah + s.al).toUInt8]))
  (putItems (codes 0) (codes 1) items ⟨head.foldl ByteArray.push file, 0, 0⟩).finish

/-- `Jpeg.writeProgressive` と同じファイル -/
def writeProgressive (c : Coeffs) : ByteArray :=
  match c.comps with
  | [y, cb, cr] =>
    let g : Grid := ⟨c.width, c.height, maxOf (·.h) c.comps, maxOf (·.v) c.comps,
      y.h * y.v + cb.h * cb.v + cr.h * cr.v⟩
    let comp (k : Component) (i offset : Nat) : ScanComp := ⟨k.h, k.v, offset, ⟨i, ⟨[], #[]⟩, ⟨[], #[]⟩⟩⟩
    let comps := [comp y 0 0, comp cb 1 (y.h * y.v), comp cr 2 (y.h * y.v + cb.h * cb.v)]
    let head := [0xff, 0xd8] ++
      segment 0xe0 [0x4a, 0x46, 0x49, 0x46, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0] ++
      segment 0xdb (quantBody 0 y.quant) ++ segment 0xdb (quantBody 1 cb.quant) ++
      segment 0xc2 (frameBody c.width c.height y.h)
    ((standardScans.foldl (putScan c.blocks g comps) ⟨head.toArray⟩).push 0xff).push 0xd9
  | _ => .empty

/-! ## ビットをまとめて読む

うまく読めたときだけ `some` を返す。おかしなところがあれば `none` にして、元の版に任せる。 -/

/-- 短い符号を一度に引く表。次の 10 ビットごとに、記号と長さ（0 は表にない）の 2 バイト -/
structure Look where
  huff : Huff
  table : ByteArray

/-- `i` から `n` 個の枠に、記号と長さを書く -/
def fillLook (sym len : UInt8) : (n : Nat) → (i : USize) → ByteArray → ByteArray
  | 0, _, t => t
  | n + 1, i, t => fillLook sym len n (i + 1) (set8 (set8 t (2 * i) sym) (2 * i + 1) len)

def Look.make (h : Huff) : Look :=
  ⟨h, h.codes.foldl (fun t (len, code, sym) =>
    if len ≤ 10 then fillLook sym len.toUInt8 (2 ^ (10 - len)) (code * 2 ^ (10 - len)).toUSize t else t)
    (zeros 2048)⟩

/-- 位置 `p` からの 25 ビット以上を、上に詰めた 32 ビット -/
@[inline] def peek (b : ByteArray) (p : USize) : UInt32 :=
  let i := p >>> 3
  (((get8 b i).toUInt32 <<< 24) ||| ((get8 b (i + 1)).toUInt32 <<< 16) ||| ((get8 b (i + 2)).toUInt32 <<< 8) |||
    (get8 b (i + 3)).toUInt32) <<< (p &&& 7).toUInt32

/-- `s` ビットの値を符号付きに直す。`x` は上に詰めたビット。`s` は 1 以上 -/
@[inline] def extendTop (x s : UInt32) : Int64 :=
  let n := (x >>> (32 - s)).toUInt64.toInt64
  if x < 0x80000000 then n - (1 <<< s.toUInt64.toInt64) + 1 else n

/-- 記号を 1 つ引く。長い符号は元の版で読む。結果は 記号 + 256 × 長さ で、0 は失敗 -/
@[inline] def Look.symbol (l : Look) (b : ByteArray) (p : USize) (x : UInt32) : UInt32 :=
  let i := (x >>> 22).toUSize
  let len := (get8 l.table (2 * i + 1)).toUInt32
  if len ≠ 0 then (get8 l.table (2 * i)).toUInt32 + 256 * len
  else longSymbol l.huff b p
where
  @[noinline] longSymbol (h : Huff) (b : ByteArray) (p : USize) : UInt32 :=
    match h.read b p.toNat with
    | .ok (sym, q) => sym.toUInt32 + 256 * (q - p.toNat).toUInt32
    | .error _ => 0

/-- AC を `k` 番目から読む。`total` は全部のビットの数。`al` は残すビットの数 -/
def readAc (l : Look) (b : ByteArray) (total : USize) : (fuel : Nat) → (k p : USize) → Array Int →
    Option (Array Int × USize)
  | 0, k, p, d => if k = 64 then some (d, p) else none
  | fuel + 1, k, p, d =>
    if 64 ≤ k then (if k = 64 ∧ p ≤ total then some (d, p) else none)
    else
      let x := peek b p
      let e := l.symbol b p x
      if e = 0 ∨ total < p then none
      else
        let len := e >>> 8
        let s := e &&& 15
        let run := ((e >>> 4) &&& 15).toUSize
        let p := p + len.toUSize
        if s = 0 then
          if run = 0 then (if p ≤ total then some (d, p) else none)
          else if run = 15 then readAc l b total fuel (k + 16) p d
          else none
        else
          let k := k + run
          -- 長い符号の後ろの値は、読み直さないと足りない
          let y := if len ≤ 10 then x <<< len else peek b p
          readAc l b total fuel (k + 1) (p + s.toUSize) (setInt d k (extendTop y s))

@[inline] def readDc (l : Look) (b : ByteArray) (total p : USize) : Option (Int64 × USize) :=
  let x := peek b p
  let e := l.symbol b p x
  let len := e >>> 8
  let s := e &&& 255
  if e = 0 ∨ 15 < s ∨ total < p + (len + s).toUSize then none
  else
    let p := p + len.toUSize
    let y := if len ≤ 10 then x <<< len else peek b p
    some (if s = 0 then 0 else extendTop y s, p + s.toUSize)

def readMcu (b : ByteArray) (total : USize) : List (Slot Look) → (preds : Array Int) → (p : USize) →
    Array (Array Int) → Option (Array Int × USize × Array (Array Int))
  | [], preds, p, out => some (preds, p, out)
  | s :: slots, preds, p, out =>
    match readDc s.dc b total p with
    | none => none
    | some (d, p) =>
      let dc := preds[s.comp]! + d.toInt
      match readAc s.ac b total 63 1 p ((Array.replicate 64 (0 : Int)).set! 0 dc) with
      | none => none
      | some (block, p) => readMcu b total slots (preds.set! s.comp dc) p (out.push block)

def readMcus (b : ByteArray) (total : USize) (slots : List (Slot Look)) : (n : Nat) → (preds : Array Int) →
    (p : USize) → Array (Array Int) → Option (Array (Array Int))
  | 0, _, _, out => some out
  | n + 1, preds, p, out =>
    match readMcu b total slots preds p out with
    | none => none
    | some (preds, p, out) => readMcus b total slots n preds p out

def readScan (slots : List (Slot Look)) (interval : Nat) :
    List ByteArray → (mcus : Nat) → Array (Array Int) → Option (Array (Array Int))
  | _, 0, out => some out
  | [], _ + 1, _ => none
  | seg :: segs, mcus + 1, out =>
    let n := if interval = 0 then mcus + 1 else min interval (mcus + 1)
    match readMcus seg (8 * seg.size).toUSize slots n #[0, 0, 0] 0 out with
    | none => none
    | some out => readScan slots interval segs (mcus + 1 - n) out

/-! ### 何回にも分けた走査。ブロックをその場で書き換える -/

/-- 続くブロックの数。`run` は 14 以下 -/
@[inline] def runLength (b : ByteArray) (run : UInt32) (p : USize) : USize :=
  if run = 0 then 1 else ((1 : UInt32) <<< run ||| (peek b p >>> (32 - run))).toUSize

/-- 1 回目の AC。結果は (ブロック, 後に続くブロックの数, 位置) -/
def firstAc (l : Look) (b : ByteArray) (total stop : USize) (al : Int64) :
    (fuel : Nat) → (k p : USize) → Array Int → Option (Array Int × USize × USize)
  | 0, _, _, _ => none
  | fuel + 1, k, p, d =>
    if stop ≤ k then (if k = stop ∧ p ≤ total then some (d, 0, p) else none)
    else
      let x := peek b p
      let e := l.symbol b p x
      if e = 0 ∨ total < p then none
      else
        let len := e >>> 8
        let s := e &&& 15
        let run := (e >>> 4) &&& 15
        let p := p + len.toUSize
        if s = 0 then
          if run < 15 then
            let q := p + run.toUSize
            if q ≤ total then some (d, runLength b run p - 1, q) else none
          else firstAc l b total stop al fuel (k + 16) p d
        else
          let k := k + run.toUSize
          let y := if len ≤ 10 then x <<< len else peek b p
          firstAc l b total stop al fuel (k + 1) (p + s.toUSize) (setInt d k (extendTop y s <<< al))

@[inline] def bitAt (b : ByteArray) (p : USize) : Bool :=
  ((get8 b (p >>> 3)) >>> (7 - (p &&& 7).toUInt8)) &&& 1 = 1

/-- `unit` は足す大きさ -/
@[inline] def correct (unit v : Int64) (x : Bool) : Int64 :=
  if x then (if v < 0 then v - unit else v + unit) else v

/-- 残りの 0 でない係数に 1 ビットずつ足す。結果の位置は `total` を超えることがある -/
def fixRest (b : ByteArray) (unit : Int64) : (n : Nat) → (k p : USize) → Array Int → Array Int × USize
  | 0, _, p, d => (d, p)
  | n + 1, k, p, d =>
    let v := getInt d k
    if v = 0 then fixRest b unit n (k + 1) p d
    else fixRest b unit n (k + 1) (p + 1) (if bitAt b p then setInt d k (correct unit v true) else d)

/-- 2 回目からの AC。`value` は、0 を `zeros` 個飛ばした次の 0 に書く値。`seek` が偽なら次の記号を読む -/
def refineAc (l : Look) (b : ByteArray) (total stop : USize) (unit : Int64) :
    (fuel : Nat) → (seek : Bool) → (zeros : UInt32) → (value : Int64) → (k p : USize) → Array Int →
    Option (Array Int × USize × USize)
  | 0, _, _, _, _, _, _ => none
  | fuel + 1, false, _, _, k, p, d =>
    if stop ≤ k then (if p ≤ total then some (d, 0, p) else none)
    else
      let x := peek b p
      let e := l.symbol b p x
      if e = 0 ∨ total < p then none
      else
        let s := e &&& 15
        let run := (e >>> 4) &&& 15
        let p := p + (e >>> 8).toUSize
        if s = 0 ∧ run < 15 then
          let (d, q) := fixRest b unit (stop - k).toNat k (p + run.toUSize) d
          if q ≤ total then some (d, runLength b run p - 1, q) else none
        else if s = 0 then refineAc l b total stop unit fuel true run 0 k p d
        else if s = 1 then
          refineAc l b total stop unit fuel true run (if bitAt b p then unit else -unit) k (p + 1) d
        else none
  | fuel + 1, true, zeros, value, k, p, d =>
    if stop ≤ k then none
    else
      let v := getInt d k
      if v = 0 then
        if zeros = 0 then
          refineAc l b total stop unit fuel false 0 0 (k + 1) p (if value = 0 then d else setInt d k value)
        else refineAc l b total stop unit fuel true (zeros - 1) value (k + 1) p d
      else refineAc l b total stop unit fuel true zeros value (k + 1) (p + 1)
          (if bitAt b p then setInt d k (correct unit v true) else d)

/-- 走査 1 区間。`Jpeg.stepBlocks` と同じ -/
def stepBlocks (kind : Kind) (b : ByteArray) (total : USize) :
    List (Nat × Slot Look) → (preds : Array Int) → (eob p : USize) → Array (Array Int) →
    Option (Array (Array Int))
  | [], _, _, _, blocks => some blocks
  | (i, s) :: order, preds, eob, p, blocks =>
    match kind with
    | .whole =>
      match readDc s.dc b total p with
      | none => none
      | some (d, p) =>
        let v := preds[s.comp]! + d.toInt
        match readAc s.ac b total 63 1 p ((Array.replicate 64 (0 : Int)).set! 0 v) with
        | none => none
        | some (block, p) => stepBlocks kind b total order (preds.set! s.comp v) eob p (blocks.set! i block)
    | .dcFirst al =>
      match readDc s.dc b total p with
      | none => none
      | some (d, p) =>
        let v := preds[s.comp]! + d.toInt
        stepBlocks kind b total order (preds.set! s.comp v) eob p
          (blocks.modify i fun d => setInt d 0 (v.toInt64 <<< al.toInt64))
    | .dcRefine al =>
      if total ≤ p then none
      else stepBlocks kind b total order preds eob (p + 1)
        (if bitAt b p then blocks.modify i fun d => setInt d 0 (getInt d 0 + (1 <<< al.toInt64)) else blocks)
    | .acFirst ss se al =>
      if 0 < eob then stepBlocks kind b total order preds (eob - 1) p blocks
      else
        let block := blocks[i]!
        let blocks := blocks.set! i #[]
        match firstAc s.ac b total (se + 1).toUSize al.toInt64 65 ss.toUSize p block with
        | none => none
        | some (block, eob, p) =>
          stepBlocks kind b total order preds eob p (blocks.set! i block)
    | .acRefine ss se al =>
      let block := blocks[i]!
      let blocks := blocks.set! i #[]
      let unit : Int64 := 1 <<< al.toInt64
      if 0 < eob then
        let (block, p) := fixRest b unit (se + 1 - ss) ss.toUSize p block
        if p ≤ total then stepBlocks kind b total order preds (eob - 1) p (blocks.set! i block)
        else none
      else
        match refineAc s.ac b total (se + 1).toUSize unit 130 false 0 0 ss.toUSize p block with
        | none => none
        | some (block, eob, p) =>
          stepBlocks kind b total order preds eob p (blocks.set! i block)

/-- リスタートで分かれた走査。`Jpeg.stepSegments` と同じ -/
def stepSegments (kind : Kind) (size : Nat) : List ByteArray → (order : List (Nat × Slot Look)) →
    Array (Array Int) → Option (Array (Array Int))
  | _, [], blocks => some blocks
  | [], _ :: _, _ => none
  | seg :: segs, order, blocks =>
    let n := if size = 0 then order.length else size
    match stepBlocks kind seg (8 * seg.size).toUSize (order.take n) #[0, 0, 0] 0 0 blocks with
    | none => none
    | some blocks => stepSegments kind size segs (order.drop n) blocks

def lookSlot (s : Slot Huff) : Slot Look := ⟨s.comp, .make s.dc, .make s.ac⟩

def orError {α} : Option α → Except String α
  | some a => .ok a
  | none => .error "速い版では読めない"

/-- 1 つの MCU に同じ成分が並ぶとき、引く表を作り直さない -/
def lookSlots : List (Slot Huff) → List (Slot Look)
  | [] => []
  | s :: rest => lookSlot s :: lookSlots rest

def engine : Engine where
  unstuff file pos := plain.unstuff file pos
  scan slots interval segs mcus := orError (readScan (lookSlots slots) interval segs mcus #[])
  step kind size segs g comps blocks := orError <|
    stepSegments kind size segs (scanOrder g (comps.map fun c => ⟨c.h, c.v, c.offset, lookSlot c.slot⟩)) blocks

/-- `Jpeg.parse` と同じ結果。読めなければ、元の版でやり直して理由を出す -/
def parse (file : ByteArray) : Except String Coeffs :=
  match parseWith engine file with
  | .ok c => .ok c
  | .error _ => Jpeg.parse file

def writeChecked (c : Coeffs) : ByteArray :=
  let file := writeProgressive c
  match parse file with
  | .ok c' => if c' = c then file else write c
  | .error _ => write c

def decode (file : ByteArray) : Except String Image :=
  match parse file with
  | .ok c => .ok (render c)
  | .error e => .error e

def encode (img : Image) (quality : Nat := 90) (subsample : Bool := false) : Except String ByteArray :=
  match encodeError img with
  | some e => .error e
  | none => .ok (write (analyze img quality subsample))

def encodeProgressive (img : Image) (quality : Nat := 90) (subsample : Bool := false) :
    Except String ByteArray :=
  match encodeError img with
  | some e => .error e
  | none => .ok (writeChecked (analyze img quality subsample))

end Hlang.Jpeg.Fast
