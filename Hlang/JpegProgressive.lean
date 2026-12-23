import Hlang.Jpeg

/-!
プログレッシブ JPEG の書き出し。

走査の分け方（10 回）と、走査ごとに最適なハフマン表を作る方法は、libjpeg の標準と同じ。

`writeChecked` は、書いたファイルを読み直して、係数が同じときだけそれを返す。違えばベースラインで書く。
だから、`writeProgressive` の正しさを証明しなくても、返したファイルは必ず元の係数に戻る
（`Hlang.JpegProgressiveProofs` の `parse_writeChecked`）。
-/

namespace Hlang.Jpeg

/-! ## 書く記号の列

表は記号の回数を数えてから決まるので、先に記号を全部並べ、後でビットにする。1 つを 1 つの数にまとめる:
下から、続くビットの値（16 ビット）、その長さ（5 ビット）、記号（9 ビット。256 は記号なし）、表の番号。 -/

@[inline] def pack (table sym len value : Nat) : Nat := value + 65536 * (len + 32 * (sym + 512 * table))

/-- 記号なしのビット 1 つ -/
@[inline] def packBit (x : Nat) : Nat := pack 0 256 1 x

/-- 記号と、その後ろの値のビット。負の数は 1 の補数 -/
@[inline] def packValue (table run : Nat) (v : Int) : Nat :=
  let s := category v
  pack table (16 * run + s) s (if 0 < v then v else v + 2 ^ s - 1).toNat

/-- 0 に向けて切り捨てる -/
@[inline] def shiftDown (v : Int) (al : Nat) : Int :=
  let n : Int := (v.natAbs >>> al : Nat)
  if v < 0 then -n else n

/-- 1 回目の DC。負の数も下へ切り捨てる。後の走査のビットを足すと元に戻る -/
def dcFirstItems (blocks : Array (Array Int)) (order : List (Nat × Slot Huff)) (al : Nat) : Array Nat := Id.run do
  let mut out := #[]
  let mut preds : Array Int := #[0, 0, 0]
  for (i, s) in order do
    let v := blocks[i]![0]! / 2 ^ al
    out := out.push (packValue (min s.comp 1) 0 (v - preds[s.comp]!))
    preds := preds.set! s.comp v
  return out

def dcRefineItems (blocks : Array (Array Int)) (order : List (Nat × Slot Huff)) (al : Nat) : Array Nat :=
  order.foldl (fun out (i, _) => out.push (packBit (blocks[i]![0]! / 2 ^ al % 2).toNat)) #[]

/-- 新しい係数がないブロックが `eob` 個続いたことを書く。`pending` は、そこで足すビット -/
def flushEob (out : Array Nat) (table eob : Nat) (pending : Array Nat) : Array Nat :=
  if eob = 0 then out
  else
    let run := eob.log2
    out.push (pack table (16 * run) run (eob - 2 ^ run)) ++ pending

def acFirstItems (blocks : Array (Array Int)) (order : List (Nat × Slot Huff)) (table ss se al : Nat) :
    Array Nat := Id.run do
  let mut out := #[]
  let mut eob := 0
  for (i, _) in order do
    let block := blocks[i]!
    let mut run := 0
    for k in [ss:se + 1] do
      let v := shiftDown block[k]! al
      if v = 0 then run := run + 1
      else
        out := flushEob out table eob #[]
        eob := 0
        for _ in [0:run / 16] do out := out.push (pack table 0xf0 0 0)
        out := out.push (packValue table (run % 16) v)
        run := 0
    if 0 < run then
      eob := eob + 1
      if eob = 0x7fff then
        out := flushEob out table eob #[]
        eob := 0
  return flushEob out table eob #[]

def acRefineItems (blocks : Array (Array Int)) (order : List (Nat × Slot Huff)) (table ss se al : Nat) :
    Array Nat := Id.run do
  let mut out := #[]
  let mut eob := 0
  -- 続いているブロックで足すビット
  let mut pending : Array Nat := #[]
  for (i, _) in order do
    let block := blocks[i]!
    -- この走査で初めて 0 でなくなる、最後の係数
    let mut last := 0
    for k in [ss:se + 1] do
      if block[k]!.natAbs >>> al = 1 then last := k
    let mut run := 0
    let mut fix : Array Nat := #[]
    for k in [ss:se + 1] do
      let v := block[k]!
      let n := v.natAbs >>> al
      if n = 0 then run := run + 1
      else
        if 15 < run ∧ k ≤ last then
          out := flushEob out table eob pending
          eob := 0
          pending := #[]
          for _ in [0:run / 16] do
            out := out.push (pack table 0xf0 0 0) ++ fix
            fix := #[]
          run := run % 16
        if 1 < n then fix := fix.push (packBit (n % 2))
        else
          out := flushEob out table eob pending
          eob := 0
          pending := #[]
          out := out.push (pack table (16 * run + 1) 1 (if v < 0 then 0 else 1)) ++ fix
          fix := #[]
          run := 0
    if 0 < run ∨ 0 < fix.size then
      eob := eob + 1
      pending := pending ++ fix
      -- libjpeg は、ためておくビットを 1000 までにしている
      if eob = 0x7fff ∨ 937 < pending.size then
        out := flushEob out table eob pending
        eob := 0
        pending := #[]
  return flushEob out table eob pending

/-! ## 最適なハフマン表（付属書 K.2） -/

/-- 0 でない最小の回数の番号。同じなら番号の大きい方 -/
def leastFreq (freq : Array Nat) (except : Option Nat) : Option Nat := Id.run do
  let mut best : Option Nat := none
  for i in [0:freq.size] do
    if freq[i]! ≠ 0 ∧ some i ≠ except then
      match best with
      | some j => if freq[i]! ≤ freq[j]! then best := some i
      | none => best := some i
  return best

/-- 記号の回数（256 個）から、長さが 16 以下で、全部 1 の符号を使わない表を作る -/
def optimalHuff (counts : Array Nat) : Huff := Id.run do
  -- 番号 256 は、全部 1 の符号を取っておくための架空の記号
  let mut freq := counts.push 1
  let mut size : Array Nat := Array.replicate 257 0
  let mut groups : Array (List Nat) := Array.ofFn (n := 257) fun i => [i.val]
  for _ in [0:257] do
    let some a := leastFreq freq none | break
    let some b := leastFreq freq (some a) | break
    freq := (freq.set! a (freq[a]! + freq[b]!)).set! b 0
    let all := groups[a]! ++ groups[b]!
    for i in all do size := size.set! i (size[i]! + 1)
    groups := (groups.set! a all).set! b []
  let mut bits : Array Nat := Array.replicate 258 0
  for s in size do
    if s ≠ 0 then bits := bits.set! s (bits[s]! + 1)
  -- 16 より長い符号を短くする
  for d in [0:241] do
    let i := 257 - d
    for _ in [0:bits[i]! / 2] do
      let mut j := i - 2
      for _ in [0:i] do
        if bits[j]! = 0 then j := j - 1
      bits := bits.set! i (bits[i]! - 2)
      bits := bits.set! (i - 1) (bits[i - 1]! + 1)
      bits := bits.set! (j + 1) (bits[j + 1]! + 2)
      bits := bits.set! j (bits[j]! - 1)
  -- 架空の記号を除く。いちばん長い符号の 1 つ
  let mut longest := 16
  for _ in [0:16] do
    if bits[longest]! = 0 then longest := longest - 1
  bits := bits.set! longest (bits[longest]! - 1)
  let mut vals : Array UInt8 := #[]
  for len in [1:258] do
    for s in [0:256] do
      if size[s]! = len then vals := vals.push s.toUInt8
  return ⟨(bits.extract 1 17).toList, vals⟩

/-! ## 走査とファイル -/

def countSymbols (items : Array Nat) (table : Nat) : Array Nat :=
  items.foldl (fun counts x =>
    let sym := x / 2097152 % 512
    if sym < 256 ∧ x / 1073741824 = table then counts.set! sym (counts[sym]! + 1) else counts)
    (Array.replicate 256 0)

/-- 記号の列をビットにする -/
def writeItems (tables : Array (Array (List Bool))) (items : Array Nat) : ByteArray :=
  (items.foldl (fun (w : Writer) x =>
    let sym := x / 2097152 % 512
    let w := if sym < 256 then w.append (tables[x / 1073741824]!)[sym]! else w
    w.append (natBits (x % 65536) (x / 65536 % 32))) {}).finish

/-- 走査 1 回。`comps` は成分の番号、`ah` は前の走査の精度（0 は初めて） -/
structure ScanSpec where
  comps : List Nat
  ss : Nat
  se : Nat
  ah : Nat
  al : Nat

/-- libjpeg の標準の分け方（3 成分の Y, Cb, Cr） -/
def standardScans : List ScanSpec := [
  ⟨[0, 1, 2], 0, 0, 0, 1⟩,
  ⟨[0], 1, 5, 0, 2⟩, ⟨[2], 1, 63, 0, 1⟩, ⟨[1], 1, 63, 0, 1⟩, ⟨[0], 6, 63, 0, 2⟩,
  ⟨[0], 1, 63, 2, 1⟩,
  ⟨[0, 1, 2], 0, 0, 1, 0⟩,
  ⟨[2], 1, 63, 1, 0⟩, ⟨[1], 1, 63, 1, 0⟩, ⟨[0], 1, 63, 1, 0⟩]

/-- 走査 1 回ぶんの、表と走査の区間と画像データ -/
def scanBytes (blocks : Array (Array Int)) (g : Grid) (comps : List ScanComp) (s : ScanSpec) : ByteArray :=
  let order := scanOrder g (s.comps.filterMap (comps[·]?))
  let table := min (s.comps.headD 0) 1
  let dc := s.ss = 0
  let items :=
    if dc then if s.ah = 0 then dcFirstItems blocks order s.al else dcRefineItems blocks order s.al
    else if s.ah = 0 then acFirstItems blocks order table s.ss s.se s.al
    else acRefineItems blocks order table s.ss s.se s.al
  let used := if dc then (if s.ah = 0 then [0, 1] else []) else [table]
  let huffs := used.map fun t => (t, optimalHuff (countSymbols items t))
  let tables := huffs.foldl (fun (a : Array (Array (List Bool))) (t, h) => a.set! t h.table) #[#[], #[]]
  let head := huffs.flatMap (fun (t, h) => segment 0xc4 (huffBody (if dc then t else 16 + t).toUInt8 h)) ++
    segment 0xda (s.comps.length.toUInt8 ::
      (s.comps.flatMap (fun c =>
        let t := min c 1
        [(c + 1).toUInt8, (if dc then (if s.ah = 0 then 16 * t else 0) else t).toUInt8]) ++
      [s.ss.toUInt8, s.se.toUInt8, (16 * s.ah + s.al).toUInt8]))
  ⟨head.toArray⟩ ++ stuff (writeItems tables items)

/-- 係数をプログレッシブのファイルにする -/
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
    let scans := standardScans.foldl (fun out s => out ++ scanBytes c.blocks g comps s) ⟨head.toArray⟩
    scans ++ ⟨#[0xff, 0xd9]⟩
  | _ => .empty

/-- 読み直して係数が同じことを確かめたファイル。違えばベースラインで書く -/
def writeChecked (c : Coeffs) : ByteArray :=
  let file := writeProgressive c
  match parse file with
  | .ok c' => if c' = c then file else write c
  | .error _ => write c

/-- 画像をプログレッシブ JPEG にする。引数は `encode` と同じ -/
def encodeProgressive (img : Image) (quality : Nat := 90) (subsample : Bool := false) :
    Except String ByteArray :=
  match encodeError img with
  | some e => .error e
  | none => .ok (writeChecked (analyze img quality subsample))

end Hlang.Jpeg
