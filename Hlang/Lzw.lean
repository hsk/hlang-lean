import Std.Data.HashMap
import Hlang.Zlib

/-!
LZW の圧縮と展開。GIF の方式（下位ビットから詰める）。

証明のために、ループは再帰で書く。ビット列の書き込みは zlib と同じものを使う。
-/

namespace Hlang.Lzw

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

end Hlang.Lzw
