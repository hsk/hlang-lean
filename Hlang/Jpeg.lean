import Hlang.Png

/-!
JPEG（ベースライン、ハフマン符号）の読み書き（外部ライブラリなし）。

* `encode`: ベースラインで書く（プログレッシブは `Hlang.JpegProgressive`）。RGBA を Y, Cb, Cr にして書く。色差は間引かない（4:4:4）か、縦横を半分にする（4:2:0）。
  JPEG に透明度はないので、A は捨てる。符号表は規格の付属書 K の例を使う。
* `decode`: 1 成分（グレー）か 3 成分のものを読む。ベースラインとプログレッシブのどちらでもよく、
  間引き方、リスタート、走査の分け方は自由。算術符号、12 ビット、CMYK は扱わない。

どちらも、量子化した係数 `Coeffs` を間にはさむ。`encode` は `analyze` と `write`、`decode` は `parse` と
`render`。失われるのは `analyze` と `render` だけで、`parse (write c)` は `c` に戻る（`Hlang.JpegProofs`）。

DCT、色の変換、間引きと補間は、libjpeg の標準の整数版と同じ式。
-/

namespace Hlang.Jpeg

abbrev Image := Png.Image

/-! ## ハフマン符号の表 -/

structure Huff where
  /-- 長さ 1, 2, …, 16 の符号の数 -/
  counts : List Nat
  /-- 符号の短い順に並べた記号 -/
  vals : Array UInt8

/-- 表の (長さ, 符号, 記号)。`first` は、長さ `len` の符号を使い切った次の値 -/
def codesFrom : (counts : List Nat) → (vals : List UInt8) → (len first : Nat) → List (Nat × Nat × UInt8)
  | [], _, _, _ => []
  | c :: cs, vals, len, first =>
    (vals.take c).mapIdx (fun j s => (len + 1, 2 * first + j, s)) ++
      codesFrom cs (vals.drop c) (len + 1) (2 * first + c)

def Huff.codes (h : Huff) : List (Nat × Nat × UInt8) := codesFrom h.counts h.vals.toList 0 0

/-- `v` の下位 `n` ビット。上のビットが先 -/
def natBits (v : Nat) : (n : Nat) → List Bool
  | 0 => []
  | n + 1 => v.testBit n :: natBits v n

/-- 記号の符号。表にない記号は空 -/
def Huff.find (h : Huff) (s : Nat) : List Bool :=
  match h.codes.find? (·.2.2.toNat == s) with
  | some (len, code, _) => natBits code len
  | none => []

/-- 記号から符号を引く表 -/
def Huff.table (h : Huff) : Array (List Bool) := Array.ofFn (n := 256) fun s => h.find s

/-! 規格の付属書 K.3 の表 -/

def lumaDc : Huff := ⟨[0,1,5,1,1,1,1,1,1,0,0,0,0,0,0,0], #[0,1,2,3,4,5,6,7,8,9,10,11]⟩

def chromaDc : Huff := ⟨[0,3,1,1,1,1,1,1,1,1,1,0,0,0,0,0], #[0,1,2,3,4,5,6,7,8,9,10,11]⟩

def lumaAc : Huff := ⟨[0,2,1,3,3,2,4,3,5,5,4,4,0,0,1,0x7d], #[
  0x01,0x02,0x03,0x00,0x04,0x11,0x05,0x12,0x21,0x31,0x41,0x06,0x13,0x51,0x61,0x07,
  0x22,0x71,0x14,0x32,0x81,0x91,0xa1,0x08,0x23,0x42,0xb1,0xc1,0x15,0x52,0xd1,0xf0,
  0x24,0x33,0x62,0x72,0x82,0x09,0x0a,0x16,0x17,0x18,0x19,0x1a,0x25,0x26,0x27,0x28,
  0x29,0x2a,0x34,0x35,0x36,0x37,0x38,0x39,0x3a,0x43,0x44,0x45,0x46,0x47,0x48,0x49,
  0x4a,0x53,0x54,0x55,0x56,0x57,0x58,0x59,0x5a,0x63,0x64,0x65,0x66,0x67,0x68,0x69,
  0x6a,0x73,0x74,0x75,0x76,0x77,0x78,0x79,0x7a,0x83,0x84,0x85,0x86,0x87,0x88,0x89,
  0x8a,0x92,0x93,0x94,0x95,0x96,0x97,0x98,0x99,0x9a,0xa2,0xa3,0xa4,0xa5,0xa6,0xa7,
  0xa8,0xa9,0xaa,0xb2,0xb3,0xb4,0xb5,0xb6,0xb7,0xb8,0xb9,0xba,0xc2,0xc3,0xc4,0xc5,
  0xc6,0xc7,0xc8,0xc9,0xca,0xd2,0xd3,0xd4,0xd5,0xd6,0xd7,0xd8,0xd9,0xda,0xe1,0xe2,
  0xe3,0xe4,0xe5,0xe6,0xe7,0xe8,0xe9,0xea,0xf1,0xf2,0xf3,0xf4,0xf5,0xf6,0xf7,0xf8,
  0xf9,0xfa]⟩

def chromaAc : Huff := ⟨[0,2,1,2,4,4,3,4,7,5,4,4,0,1,2,0x77], #[
  0x00,0x01,0x02,0x03,0x11,0x04,0x05,0x21,0x31,0x06,0x12,0x41,0x51,0x07,0x61,0x71,
  0x13,0x22,0x32,0x81,0x08,0x14,0x42,0x91,0xa1,0xb1,0xc1,0x09,0x23,0x33,0x52,0xf0,
  0x15,0x62,0x72,0xd1,0x0a,0x16,0x24,0x34,0xe1,0x25,0xf1,0x17,0x18,0x19,0x1a,0x26,
  0x27,0x28,0x29,0x2a,0x35,0x36,0x37,0x38,0x39,0x3a,0x43,0x44,0x45,0x46,0x47,0x48,
  0x49,0x4a,0x53,0x54,0x55,0x56,0x57,0x58,0x59,0x5a,0x63,0x64,0x65,0x66,0x67,0x68,
  0x69,0x6a,0x73,0x74,0x75,0x76,0x77,0x78,0x79,0x7a,0x82,0x83,0x84,0x85,0x86,0x87,
  0x88,0x89,0x8a,0x92,0x93,0x94,0x95,0x96,0x97,0x98,0x99,0x9a,0xa2,0xa3,0xa4,0xa5,
  0xa6,0xa7,0xa8,0xa9,0xaa,0xb2,0xb3,0xb4,0xb5,0xb6,0xb7,0xb8,0xb9,0xba,0xc2,0xc3,
  0xc4,0xc5,0xc6,0xc7,0xc8,0xc9,0xca,0xd2,0xd3,0xd4,0xd5,0xd6,0xd7,0xd8,0xd9,0xda,
  0xe2,0xe3,0xe4,0xe5,0xe6,0xe7,0xe8,0xe9,0xea,0xf2,0xf3,0xf4,0xf5,0xf6,0xf7,0xf8,
  0xf9,0xfa]⟩

def lumaDcTable : Array (List Bool) := lumaDc.table
def lumaAcTable : Array (List Bool) := lumaAc.table
def chromaDcTable : Array (List Bool) := chromaDc.table
def chromaAcTable : Array (List Bool) := chromaAc.table

/-! ## ブロックをビット列にする

ブロックは 64 個の係数で、ジグザグ順。先頭が DC、残りが AC。 -/

/-- 絶対値のビット数 -/
def category (v : Int) : Nat := if v = 0 then 0 else v.natAbs.log2 + 1

/-- 値のビット。負の数は 1 の補数 -/
def valueBits (v : Int) : List Bool :=
  let s := category v
  natBits (if 0 < v then v else v + 2 ^ s - 1).toNat s

/-- `run` 個の 0 の後ろに、0 でない `v` が来る。0 が 16 個以上なら `f0` で 16 個ずつ送る -/
def runBits (t : Array (List Bool)) (run : Nat) (v : Int) : List Bool :=
  if run < 16 then t[16 * run + category v]! ++ valueBits v
  else t[0xf0]! ++ runBits t (run - 16) v

/-- AC の列。`run` は直前の 0 の数。0 のまま終わるときは記号 0 を書く -/
def acBits (t : Array (List Bool)) : (run : Nat) → List Int → List Bool
  | 0, [] => []
  | _ + 1, [] => t[0]!
  | run, v :: vs => if v = 0 then acBits t (run + 1) vs else runBits t run v ++ acBits t 0 vs

/-- DC は、同じ成分の前のブロックとの差を書く -/
def blockBits (dc ac : Array (List Bool)) (pred : Int) (block : Array Int) : List Bool :=
  t0 ++ acBits ac 0 (block.toList.drop 1)
where t0 := let d := block[0]! - pred; dc[category d]! ++ valueBits d

/-! ## ビットを書く -/

/-- `acc` は、まだバイトになっていない `n` ビット -/
structure Writer where
  out : ByteArray := .empty
  acc : Nat := 0
  n : Nat := 0

def Writer.push (w : Writer) (b : Bool) : Writer :=
  let acc := 2 * w.acc + b.toNat
  if w.n = 7 then ⟨w.out.push acc.toUInt8, 0, 0⟩ else ⟨w.out, acc, w.n + 1⟩

def Writer.append (w : Writer) (bits : List Bool) : Writer := bits.foldl Writer.push w

/-- 1 のビットを足して、バイトの境目にそろえる -/
def Writer.finish (w : Writer) : ByteArray := (w.append (List.replicate ((8 - w.n) % 8) true)).out

/-- 走査に出てくるブロックの種類。`Table` は書くときは符号、読むときは `Huff` -/
structure Slot (Table : Type) where
  comp : Nat
  dc : Table
  ac : Table

def writeBlocks : List (Slot (Array (List Bool))) → List (Array Int) → (preds : Array Int) → Writer → Writer
  | s :: order, block :: blocks, preds, w =>
    writeBlocks order blocks (preds.set! s.comp block[0]!)
      (w.append (blockBits s.dc s.ac preds[s.comp]! block))
  | _, _, _, w => w

/-- `ff` の後ろに 0 を足し、マーカーと区別できるようにする -/
def stuff (b : ByteArray) : ByteArray :=
  b.data.foldl (fun out x => if x = 0xff then (out.push x).push 0 else out.push x) .empty

/-! ## ビットを読む -/

def bit (b : ByteArray) (p : Nat) : Bool := b[p / 8]!.toNat.testBit (7 - p % 8)

/-- 位置 `p` から符号を 1 つ読む。(記号, 次の位置)。`first` と `index` は、
ここまでの長さの符号を使い切った次の値と、記号の番号 -/
def readSymbol (b : ByteArray) (vals : Array UInt8) :
    (counts : List Nat) → (p code first index : Nat) → Except String (Nat × Nat)
  | [], _, _, _, _ => .error "符号表にない符号"
  | c :: cs, p, code, first, index =>
    if p < 8 * b.size then
      let code := 2 * code + (bit b p).toNat
      let first := 2 * first
      if code < first + c then .ok (vals[index + (code - first)]!.toNat, p + 1)
      else readSymbol b vals cs (p + 1) code (first + c) (index + c)
    else .error "画像データが途中で終わっている"

def Huff.read (h : Huff) (b : ByteArray) (p : Nat) : Except String (Nat × Nat) :=
  readSymbol b h.vals h.counts p 0 0 0

/-- `n` ビットの数 -/
def readBits (b : ByteArray) : (n p acc : Nat) → Except String (Nat × Nat)
  | 0, p, acc => .ok (acc, p)
  | n + 1, p, acc =>
    if p < 8 * b.size then readBits b n (p + 1) (2 * acc + (bit b p).toNat)
    else .error "画像データが途中で終わっている"

/-- `s` ビットの値 `n` を、符号付きに直す -/
def extend (n s : Nat) : Int := if 2 * n < 2 ^ s then (n : Int) - 2 ^ s + 1 else n

def readValue (b : ByteArray) (s p : Nat) : Except String (Int × Nat) :=
  match readBits b s p 0 with
  | .ok (n, p) => .ok (extend n s, p)
  | .error e => .error e

def pushZeros (out : Array Int) : (n : Nat) → Array Int
  | 0 => out
  | n + 1 => pushZeros (out.push 0) n

/-- 残り `rest` 個の AC を読む。`fuel` は記号の数の上限 -/
def readAc (h : Huff) (b : ByteArray) : (fuel rest p : Nat) → Array Int → Except String (Array Int × Nat)
  | _, 0, p, out => .ok (out, p)
  | 0, _ + 1, _, _ => .error "係数が多すぎる"
  | fuel + 1, rest + 1, p, out =>
    match h.read b p with
    | .error e => .error e
    | .ok (sym, p) =>
      let run := sym / 16
      let s := sym % 16
      if s = 0 then
        if run = 0 then .ok (pushZeros out (rest + 1), p)
        else if run = 15 ∧ 15 ≤ rest then readAc h b fuel (rest - 15) p (pushZeros out 16)
        else .error "係数の記号が不正"
      else if run ≤ rest then
        match readValue b s p with
        | .error e => .error e
        | .ok (v, p) => readAc h b fuel (rest - run) p ((pushZeros out run).push v)
      else .error "係数が多すぎる"

def readBlock (s : Slot Huff) (b : ByteArray) (pred : Int) (p : Nat) : Except String (Array Int × Nat) :=
  match s.dc.read b p with
  | .error e => .error e
  | .ok (size, p) =>
    if size < 16 then
      match readValue b size p with
      | .error e => .error e
      | .ok (d, p) => readAc s.ac b 63 63 p ((Array.emptyWithCapacity 64).push (pred + d))
    else .error "DC の記号が不正"

def readBlocks (b : ByteArray) : List (Slot Huff) → (preds : Array Int) → (p : Nat) →
    Array (Array Int) → Except String (Array (Array Int))
  | [], _, _, out => .ok out
  | s :: order, preds, p, out =>
    match readBlock s b preds[s.comp]! p with
    | .error e => .error e
    | .ok (block, p) => readBlocks b order (preds.set! s.comp block[0]!) p (out.push block)

/-- 画像データを、`ff 00` を戻しながら次のマーカーまで読む。リスタートの所で切り分ける。
`cur` は読みかけの区間 -/
def unstuff (file : ByteArray) : (fuel pos : Nat) → (cur : ByteArray) → Array ByteArray → Array ByteArray
  | 0, _, cur, done => done.push cur
  | fuel + 1, pos, cur, done =>
    if file.size ≤ pos then done.push cur
    else if file[pos]! ≠ 0xff then unstuff file fuel (pos + 1) (cur.push file[pos]!) done
    else if file.size ≤ pos + 1 then done.push cur
    else
      let m := file[pos + 1]!
      if m = 0 then unstuff file fuel (pos + 2) (cur.push 0xff) done
      else if m = 0xff then unstuff file fuel (pos + 1) cur done
      else if 0xd0 ≤ m ∧ m ≤ 0xd7 then unstuff file fuel (pos + 2) .empty (done.push cur)
      else done.push cur

/-- `mcus` は残りの MCU の数、`interval` はリスタートの間隔（0 はなし） -/
def readScan (layout : List (Slot Huff)) (interval : Nat) :
    List ByteArray → (mcus : Nat) → Array (Array Int) → Except String (Array (Array Int))
  | _, 0, out => .ok out
  | [], _ + 1, _ => .error "画像データが足りない"
  | seg :: segs, mcus + 1, out =>
    let n := if interval = 0 then mcus + 1 else min interval (mcus + 1)
    match readBlocks seg (List.replicate n layout).flatten #[0, 0, 0] 0 out with
    | .error e => .error e
    | .ok out => readScan layout interval segs (mcus + 1 - n) out

/-! ## 何回にも分けた走査

プログレッシブでは、1 つのブロックの係数が何回もの走査に分かれる。走査ごとに、係数の範囲
`ss`〜`se` と、下に何ビット残すか `al` が決まっている。同じ範囲の 2 回目からは 1 ビットずつ足す。 -/

inductive Kind where
  /-- ベースライン。64 個の係数を全部読む -/
  | whole
  | dcFirst (al : Nat)
  | dcRefine (al : Nat)
  | acFirst (ss se al : Nat)
  | acRefine (ss se al : Nat)

/-- 残りが全部 0 のブロックが続く数。`2 ^ run` に、続く `run` ビットを足したもの -/
def readRun (b : ByteArray) (run p : Nat) : Except String (Nat × Nat) :=
  match readBits b run p 0 with
  | .ok (n, p) => .ok (2 ^ run + n, p)
  | .error e => .error e

/-- 1 回目の AC。残り `rest` 個を読む。(係数, この後に続く 0 だけのブロックの数, 位置) -/
def readFirstAc (h : Huff) (b : ByteArray) (al : Nat) :
    (fuel rest p : Nat) → Array Int → Except String (Array Int × Nat × Nat)
  | _, 0, p, out => .ok (out, 0, p)
  | 0, _ + 1, _, _ => .error "係数が多すぎる"
  | fuel + 1, rest + 1, p, out =>
    match h.read b p with
    | .error e => .error e
    | .ok (sym, p) =>
      let run := sym / 16
      let s := sym % 16
      if s = 0 then
        if run < 15 then
          match readRun b run p with
          | .error e => .error e
          | .ok (n, p) => .ok (pushZeros out (rest + 1), n - 1, p)
        else if run = 15 ∧ 15 ≤ rest then readFirstAc h b al fuel (rest - 15) p (pushZeros out 16)
        else .error "係数の記号が不正"
      else if run ≤ rest then
        match readValue b s p with
        | .error e => .error e
        | .ok (v, p) => readFirstAc h b al fuel (rest - run) p ((pushZeros out run).push (v * 2 ^ al))
      else .error "係数が多すぎる"

/-- 0 でない係数に 1 ビット足す。絶対値が増える向き -/
def correct (al : Nat) (c : Int) (x : Bool) : Int :=
  if x then (if c < 0 then c - 2 ^ al else c + 2 ^ al) else c

/-- `old` の `k` 番目から `n` 個の中で、0 を `zeros` 個飛ばし、その次の 0 の場所を探す。
途中の 0 でない係数には 1 ビットずつ足す。(その場所より後の数, その次の番号, 位置, 係数) -/
def skipZeros (b : ByteArray) (al : Nat) (old : Array Int) :
    (n zeros k p : Nat) → Array Int → Except String (Nat × Nat × Nat × Array Int)
  | 0, _, _, _, _ => .error "係数が多すぎる"
  | n + 1, zeros, k, p, out =>
    if old[k]! = 0 then
      match zeros with
      | 0 => .ok (n, k + 1, p, out)
      | zeros + 1 => skipZeros b al old n zeros (k + 1) p (out.push 0)
    else if p < 8 * b.size then
      skipZeros b al old n zeros (k + 1) (p + 1) (out.push (correct al old[k]! (bit b p)))
    else .error "画像データが途中で終わっている"

/-- 新しい係数がもうないとき、残りの 0 でない係数に 1 ビットずつ足す -/
def correctRest (b : ByteArray) (al : Nat) (old : Array Int) :
    (n k p : Nat) → Array Int → Except String (Array Int × Nat)
  | 0, _, p, out => .ok (out, p)
  | n + 1, k, p, out =>
    if old[k]! = 0 then correctRest b al old n (k + 1) p (out.push 0)
    else if p < 8 * b.size then
      correctRest b al old n (k + 1) (p + 1) (out.push (correct al old[k]! (bit b p)))
    else .error "画像データが途中で終わっている"

/-- 2 回目からの AC。結果は `readFirstAc` と同じ形 -/
def readRefineAc (h : Huff) (b : ByteArray) (al : Nat) (old : Array Int) :
    (fuel rest k p : Nat) → Array Int → Except String (Array Int × Nat × Nat)
  | _, 0, _, p, out => .ok (out, 0, p)
  | 0, _ + 1, _, _, _ => .error "係数が多すぎる"
  | fuel + 1, rest + 1, k, p, out =>
    match h.read b p with
    | .error e => .error e
    | .ok (sym, p) =>
      let run := sym / 16
      let s := sym % 16
      if s = 0 ∧ run < 15 then
        match readRun b run p with
        | .error e => .error e
        | .ok (n, p) =>
          match correctRest b al old (rest + 1) k p out with
          | .error e => .error e
          | .ok (out, p) => .ok (out, n - 1, p)
      else if s ≤ 1 then
        match readValue b s p with
        | .error e => .error e
        | .ok (v, p) =>
          match skipZeros b al old (rest + 1) run k p out with
          | .error e => .error e
          | .ok (rest, k, p, out) => readRefineAc h b al old fuel rest k p (out.push (v * 2 ^ al))
      else .error "係数の記号が不正"

/-- 1 回の走査の中で、ブロックからブロックへ渡す値 -/
structure Cursor where
  /-- 同じ成分の直前の DC -/
  pred : Int
  /-- 残りが全部 0 のブロックが、あといくつ続くか -/
  eob : Nat
  /-- ビットの位置 -/
  pos : Nat

/-- 1 つのブロックに、1 回の走査の分を重ねる -/
def stepBlock (kind : Kind) (s : Slot Huff) (b : ByteArray) (block : Array Int) (c : Cursor) :
    Except String (Array Int × Cursor) :=
  match kind with
  | .whole =>
    match readBlock s b c.pred c.pos with
    | .error e => .error e
    | .ok (block, p) => .ok (block, ⟨block[0]!, c.eob, p⟩)
  | .dcFirst al =>
    match s.dc.read b c.pos with
    | .error e => .error e
    | .ok (size, p) =>
      if size < 16 then
        match readValue b size p with
        | .error e => .error e
        | .ok (d, p) => .ok (block.set! 0 ((c.pred + d) * 2 ^ al), ⟨c.pred + d, c.eob, p⟩)
      else .error "DC の記号が不正"
  | .dcRefine al =>
    if c.pos < 8 * b.size then
      .ok (if bit b c.pos then block.set! 0 (block[0]! + 2 ^ al) else block, ⟨c.pred, c.eob, c.pos + 1⟩)
    else .error "画像データが途中で終わっている"
  | .acFirst ss se al =>
    if 0 < c.eob then .ok (block, ⟨c.pred, c.eob - 1, c.pos⟩)
    else match readFirstAc s.ac b al 64 (se + 1 - ss) c.pos (block.extract 0 ss) with
      | .error e => .error e
      | .ok (out, eob, p) => .ok (out ++ block.extract (se + 1) block.size, ⟨c.pred, eob, p⟩)
  | .acRefine ss se al =>
    if 0 < c.eob then
      match correctRest b al block (se + 1 - ss) ss c.pos (block.extract 0 ss) with
      | .error e => .error e
      | .ok (out, p) => .ok (out ++ block.extract (se + 1) block.size, ⟨c.pred, c.eob - 1, p⟩)
    else match readRefineAc s.ac b al block 64 (se + 1 - ss) ss c.pos (block.extract 0 ss) with
      | .error e => .error e
      | .ok (out, eob, p) => .ok (out ++ block.extract (se + 1) block.size, ⟨c.pred, eob, p⟩)

/-- 走査 1 区間。`order` は (ブロックの番号, 種類) の並び -/
def stepBlocks (kind : Kind) (b : ByteArray) : (order : List (Nat × Slot Huff)) →
    (preds : Array Int) → (eob pos : Nat) → Array (Array Int) → Except String (Array (Array Int))
  | [], _, _, _, blocks => .ok blocks
  | (i, s) :: order, preds, eob, pos, blocks =>
    match stepBlock kind s b blocks[i]! ⟨preds[s.comp]!, eob, pos⟩ with
    | .error e => .error e
    | .ok (block, c) => stepBlocks kind b order (preds.set! s.comp c.pred) c.eob c.pos (blocks.set! i block)

/-- リスタートで分かれた走査。`size` は 1 区間のブロックの数（0 は分かれていない） -/
def stepSegments (kind : Kind) (size : Nat) : List ByteArray → (order : List (Nat × Slot Huff)) →
    Array (Array Int) → Except String (Array (Array Int))
  | _, [], blocks => .ok blocks
  | [], _ :: _, _ => .error "画像データが足りない"
  | seg :: segs, order, blocks =>
    let n := if size = 0 then order.length else size
    match stepBlocks kind seg (order.take n) #[0, 0, 0] 0 0 blocks with
    | .error e => .error e
    | .ok blocks => stepSegments kind size segs (order.drop n) blocks

/-! ## 係数とファイル -/

structure Component where
  /-- 間引きの比。4:2:0 なら輝度が 2, 2 で、色差が 1, 1 -/
  h : Nat
  v : Nat
  /-- 量子化表（ジグザグ順） -/
  quant : Array Nat
  deriving DecidableEq

/-- 量子化した係数。JPEG ファイルが表している中身 -/
structure Coeffs where
  width : Nat
  height : Nat
  comps : List Component
  /-- 色が Y, Cb, Cr ではなく R, G, B のまま -/
  rgb : Bool
  /-- MCU の順に並んだブロック。1 つの MCU に、成分ごとに `h * v` 個ある -/
  blocks : Array (Array Int)
  deriving DecidableEq

def maxOf (f : Component → Nat) (comps : List Component) : Nat := comps.foldl (fun m c => max m (f c)) 1

def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

/-- 横と縦の MCU の数 -/
def mcuCount (width height : Nat) (comps : List Component) : Nat × Nat :=
  (ceilDiv width (8 * maxOf (·.h) comps), ceilDiv height (8 * maxOf (·.v) comps))

/-- 1 つの MCU に並ぶブロック -/
def layout {T : Type} (comps : List (Component × T × T)) : List (Slot T) :=
  (comps.zipIdx.map fun ((c, dc, ac), i) => List.replicate (c.h * c.v) ⟨i, dc, ac⟩).flatten

def be16 (n : Nat) : List UInt8 := [(n / 256).toUInt8, n.toUInt8]

/-- マーカーと長さを付けた区間 -/
def segment (marker : UInt8) (body : List UInt8) : List UInt8 :=
  0xff :: marker :: (be16 (body.length + 2) ++ body)

def quantBody (id : UInt8) (q : Array Nat) : List UInt8 := id :: q.toList.map Nat.toUInt8

/-- `id` の上位 4 ビットは、0 が DC、1 が AC -/
def huffBody (id : UInt8) (h : Huff) : List UInt8 := id :: (h.counts.map Nat.toUInt8 ++ h.vals.toList)

def frameBody (width height sampling : Nat) : List UInt8 :=
  8 :: (be16 height ++ be16 width ++ [3, 1, (17 * sampling).toUInt8, 0, 2, 0x11, 1, 3, 0x11, 1])

/-- 画像データの前の部分。`sampling` は輝度の比（1 か 2） -/
def header (width height sampling : Nat) (luma chroma : Array Nat) : List UInt8 :=
  [0xff, 0xd8] ++
  segment 0xe0 [0x4a, 0x46, 0x49, 0x46, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0] ++
  segment 0xdb (quantBody 0 luma) ++ segment 0xdb (quantBody 1 chroma) ++
  segment 0xc0 (frameBody width height sampling) ++
  segment 0xc4 (huffBody 0x00 lumaDc) ++ segment 0xc4 (huffBody 0x10 lumaAc) ++
  segment 0xc4 (huffBody 0x01 chromaDc) ++ segment 0xc4 (huffBody 0x11 chromaAc) ++
  segment 0xda [3, 1, 0x00, 2, 0x11, 3, 0x11, 0, 63, 0]

/-- 係数をファイルにする。扱う形は `Coeffs.Writable`（`Hlang.JpegProofs`） -/
def write (c : Coeffs) : ByteArray :=
  match c.comps with
  | [y, cb, cr] =>
    let (across, down) := mcuCount c.width c.height c.comps
    let slots := layout [(y, lumaDcTable, lumaAcTable), (cb, chromaDcTable, chromaAcTable),
      (cr, chromaDcTable, chromaAcTable)]
    let order := (List.replicate (across * down) slots).flatten
    let scan := (writeBlocks order c.blocks.toList #[0, 0, 0] {}).finish
    ⟨(header c.width c.height y.h y.quant cb.quant).toArray⟩ ++ stuff scan ++ ⟨#[0xff, 0xd9]⟩
  | _ => .empty

/-! ## ファイルを読む -/

def nat16 (hi lo : UInt8) : Nat := 256 * hi.toNat + lo.toNat

/-- 量子化表の区間。(番号, 表) の列 -/
def readQuants : (fuel : Nat) → List UInt8 → Except String (List (Nat × Array Nat))
  | _, [] => .ok []
  | 0, _ => .error "量子化表が多すぎる"
  | fuel + 1, id :: rest =>
    let wide := id.toNat / 16
    let size := if wide = 0 then 64 else 128
    if 1 < wide ∨ 3 < id.toNat % 16 ∨ rest.length < size then .error "量子化表が不正"
    else
      let body := rest.take size
      let q := if wide = 0 then body.map (·.toNat)
        else (List.range 64).map fun i => nat16 (body[2 * i]?.getD 0) (body[2 * i + 1]?.getD 0)
      if q.contains 0 then .error "量子化表に 0 がある"
      else match readQuants fuel (rest.drop size) with
        | .ok more => .ok (more ++ [(id.toNat % 16, q.toArray)])
        | .error e => .error e

/-- 各長さで、符号が足りているか。`left` は残りの符号の数 -/
def countsFit : List Nat → (left : Nat) → Bool
  | [], _ => true
  | c :: cs, left => c ≤ 2 * left && countsFit cs (2 * left - c)

/-- ハフマン符号の表の区間。(番号, 表) の列。番号の上位 4 ビットは、0 が DC、1 が AC -/
def readHuffs : (fuel : Nat) → List UInt8 → Except String (List (Nat × Huff))
  | _, [] => .ok []
  | 0, _ => .error "符号表が多すぎる"
  | fuel + 1, id :: rest =>
    let counts := (rest.take 16).map (·.toNat)
    let total := counts.sum
    if 31 < id.toNat ∨ 3 < id.toNat % 16 ∨ rest.length < 16 + total ∨ countsFit counts 1 = false then
      .error "符号表が不正"
    else match readHuffs fuel (rest.drop (16 + total)) with
      | .ok more => .ok (more ++ [(id.toNat, ⟨counts, ((rest.drop 16).take total).toArray⟩)])
      | .error e => .error e

/-- (成分の番号, 横の比, 縦の比, 量子化表の番号) -/
abbrev FrameComp := Nat × Nat × Nat × Nat

structure Frame where
  width : Nat
  height : Nat
  comps : List FrameComp

def readFrameComps : List UInt8 → Except String (List FrameComp)
  | [] => .ok []
  | id :: hv :: q :: rest =>
    let h := hv.toNat / 16
    let v := hv.toNat % 16
    if h = 0 ∨ 4 < h ∨ v = 0 ∨ 4 < v then .error "間引きの比が不正"
    else match readFrameComps rest with
      | .ok more => .ok ((id.toNat, h, v, q.toNat) :: more)
      | .error e => .error e
  | _ => .error "フレームの長さが不正"

def readFrame : List UInt8 → Except String Frame
  | depth :: h1 :: h0 :: w1 :: w0 :: n :: rest =>
    let width := nat16 w1 w0
    let height := nat16 h1 h0
    if depth ≠ 8 then .error "8 ビット以外は未対応"
    else if n ≠ 1 ∧ n ≠ 3 then .error "1 成分と 3 成分以外は未対応"
    else if rest.length ≠ 3 * n.toNat then .error "フレームの長さが不正"
    else if width = 0 ∨ height = 0 ∨ Png.maxPixels < width * height then .error "画像の大きさが範囲外"
    else match readFrameComps rest with
      | .ok comps => .ok ⟨width, height, comps⟩
      | .error e => .error e
  | _ => .error "フレームの長さが不正"

/-- 画像データの前までに読んだもの。表は、後から来たものが前 -/
structure State where
  quants : List (Nat × Array Nat) := []
  huffs : List (Nat × Huff) := []
  frame : Option Frame := none
  interval : Nat := 0
  jfif : Bool := false
  /-- Adobe の区間にある色の変換の番号 -/
  adobe : Option UInt8 := none
  progressive : Bool := false

/-- 画像データ以外の区間 1 つ -/
def readSegment (marker : UInt8) (body : List UInt8) (st : State) : Except String State :=
  if marker = 0xdb then
    match readQuants body.length body with
    | .ok q => .ok { st with quants := q ++ st.quants }
    | .error e => .error e
  else if marker = 0xc4 then
    match readHuffs body.length body with
    | .ok h => .ok { st with huffs := h ++ st.huffs }
    | .error e => .error e
  else if marker = 0xc0 ∨ marker = 0xc1 ∨ marker = 0xc2 then
    if st.frame.isSome then .error "フレームが 2 つある"
    else match readFrame body with
      | .ok f => .ok { st with frame := some f, progressive := marker == 0xc2 }
      | .error e => .error e
  else if 0xc0 ≤ marker ∧ marker ≤ 0xcf then .error "未対応の圧縮方式"
  else if marker = 0xdd then
    match body with
    | [a, b] => .ok { st with interval := nat16 a b }
    | _ => .error "リスタートの間隔が不正"
  else if marker = 0xe0 ∧ body.take 5 = [0x4a, 0x46, 0x49, 0x46, 0] then .ok { st with jfif := true }
  else if marker = 0xee ∧ body.take 5 = [0x41, 0x64, 0x6f, 0x62, 0x65] ∧ 12 ≤ body.length then
    .ok { st with adobe := body[11]? }
  else .ok st

/-- 走査の区間の中の (成分の番号, 符号表の番号) -/
def readScanComps : (n : Nat) → List UInt8 → Except String (List (Nat × Nat))
  | 0, [0, 63, 0] => .ok []
  | n + 1, id :: t :: rest =>
    match readScanComps n rest with
    | .ok more => .ok ((id.toNat, t.toNat) :: more)
    | .error e => .error e
  | _, _ => .error "走査の指定が不正"

/-- フレームの成分に、量子化表と符号表を結び付ける -/
def resolve (st : State) : List FrameComp → List (Nat × Nat) →
    Except String (List (Component × Huff × Huff))
  | [], [] => .ok []
  | (id, h, v, q) :: comps, (id', t) :: scan =>
    if id ≠ id' then .error "走査の成分がフレームと違う"
    else match st.quants.lookup q, st.huffs.lookup (t / 16), st.huffs.lookup (16 + t % 16) with
      | some quant, some dc, some ac =>
        match resolve st comps scan with
        | .ok more => .ok ((⟨h, v, quant⟩, dc, ac) :: more)
        | .error e => .error e
      | _, _, _ => .error "表がない"
  | _, _ => .error "走査の成分の数がフレームと違う"

/-- 成分が 1 つなら、間引きの比には意味がない -/
def single {T : Type} : List (Component × T) → List (Component × T)
  | [(c, t)] => [({ c with h := 1, v := 1 }, t)]
  | comps => comps

/-- 色が R, G, B のままか。libjpeg と同じ見分け方 -/
def isRgb (st : State) (ids : List Nat) : Bool :=
  if st.jfif then false
  else match st.adobe with
    | some t => t == 0
    | none => ids == [0x52, 0x47, 0x42]

/-! ### 走査が何回もあるファイル -/

/-- 走査の回数の上限。小さいファイルで、大きな画像の全ブロックを何度もたどらせないため -/
def maxScans : Nat := 500

/-- 走査の種類。`n` は成分の数 -/
def scanKind (progressive : Bool) (n ss se ah al : Nat) : Except String Kind :=
  if progressive = false then
    if ss = 0 ∧ se = 63 ∧ ah = 0 ∧ al = 0 then .ok .whole else .error "走査の指定が不正"
  else if 13 < al ∨ (ah ≠ 0 ∧ ah ≠ al + 1) then .error "走査の指定が不正"
  else if ss = 0 then
    if se ≠ 0 then .error "走査の指定が不正"
    else .ok (if ah = 0 then .dcFirst al else .dcRefine al)
  else if n ≠ 1 ∨ se < ss ∨ 63 < se then .error "走査の指定が不正"
  else .ok (if ah = 0 then .acFirst ss se al else .acRefine ss se al)

/-- 走査の区間を、(成分の番号, 符号表の番号) の列と、残りの 3 バイトに分ける -/
def splitScan : (n : Nat) → List UInt8 → Except String (List (Nat × Nat) × UInt8 × UInt8 × UInt8)
  | 0, [ss, se, a] => .ok ([], ss, se, a)
  | n + 1, id :: t :: rest =>
    match splitScan n rest with
    | .ok (more, r) => .ok ((id.toNat, t.toNat) :: more, r)
    | .error e => .error e
  | _, _ => .error "走査の指定が不正"

/-- 走査に出てくる成分 -/
structure ScanComp (Table : Type := Huff) where
  h : Nat
  v : Nat
  /-- MCU の中で、この成分が始まる番号 -/
  offset : Nat
  slot : Slot Table

/-- 画像全体での、ブロックの並べ方 -/
structure Grid where
  width : Nat
  height : Nat
  hmax : Nat
  vmax : Nat
  /-- 1 つの MCU のブロックの数 -/
  per : Nat

def Grid.across (g : Grid) : Nat := ceilDiv g.width (8 * g.hmax)
def Grid.down (g : Grid) : Nat := ceilDiv g.height (8 * g.vmax)

/-- 走査がブロックをたどる順。成分が 1 つなら、画像の中にあるブロックだけを、行ごとに左から -/
def scanOrder {T : Type} (g : Grid) : List (ScanComp T) → List (Nat × Slot T)
  | [c] =>
    let bw := ceilDiv (ceilDiv (g.width * c.h) g.hmax) 8
    let bh := ceilDiv (ceilDiv (g.height * c.v) g.vmax) 8
    (List.range (bw * bh)).map fun i =>
      let x := i % bw
      let y := i / bw
      ((y / c.v * g.across + x / c.h) * g.per + c.offset + y % c.v * c.h + x % c.h, c.slot)
  | comps => (List.range (g.across * g.down)).flatMap fun m =>
      comps.flatMap fun c => (List.range (c.h * c.v)).map fun j => (m * g.per + c.offset + j, c.slot)

/-- 画像データの読み方。速い版（`Hlang.JpegFast`）は、ここだけを差し替える -/
structure Engine where
  unstuff : (file : ByteArray) → (pos : Nat) → List ByteArray
  /-- 全成分が入った、ベースラインの 1 回の走査。引数は `readScan` と同じ -/
  scan : List (Slot Huff) → (interval : Nat) → List ByteArray → (mcus : Nat) →
    Except String (Array (Array Int))
  /-- 何回にも分けた走査の 1 回。`size` は `stepSegments` と同じ -/
  step : Kind → (size : Nat) → List ByteArray → Grid → List ScanComp → Array (Array Int) →
    Except String (Array (Array Int))

def plain : Engine where
  unstuff file pos := (unstuff file (file.size - pos) pos .empty #[]).toList
  scan slots interval segs mcus := readScan slots interval segs mcus #[]
  step kind size segs g comps blocks := stepSegments kind size segs (scanOrder g comps) blocks

/-- `pos` から後ろで、画像データを終わらせるマーカーの位置。なければファイルの大きさ -/
def scanEnd (file : ByteArray) : (fuel pos : Nat) → Nat
  | 0, _ => file.size
  | fuel + 1, pos =>
    if file.size ≤ pos + 1 then file.size
    else if file[pos]! ≠ 0xff then scanEnd file fuel (pos + 1)
    else
      let m := file[pos + 1]!
      if m = 0xff then scanEnd file fuel (pos + 1)
      else if m = 0 ∨ (0xd0 ≤ m ∧ m ≤ 0xd7) then scanEnd file fuel (pos + 2)
      else pos

/-- 走査を重ねる途中 -/
structure Partial where
  blocks : Array (Array Int)
  /-- 成分ごとの量子化表。その成分の最初の走査のときのもの -/
  quants : Array (Option (Array Nat))
  scans : Nat := 0

/-- 成分ごとの (番号, 横の比, 縦の比, 量子化表の番号, MCU の中で始まる番号) -/
def withOffsets : (offset : Nat) → List FrameComp → List (FrameComp × Nat)
  | _, [] => []
  | offset, c :: rest => (c, offset) :: withOffsets (offset + c.2.1 * c.2.2.1) rest

/-- 走査 1 回を重ねる -/
def stepScan (engine : Engine) (file : ByteArray) (st : State) (g : Grid) (comps : List FrameComp) (body : List UInt8)
    (pos : Nat) (done : Partial) : Except String Partial := do
  let n :: rest := body | throw "走査の指定が不正"
  if n = 0 ∨ comps.length < n.toNat then throw "走査の指定が不正"
  -- ここで分けておくと、速い版がブロックをその場で書き換えられる
  let ⟨blocks, latched, scans⟩ := done
  if maxScans ≤ scans then throw "走査が多すぎる"
  let (picks, ss, se, a) ← splitScan n.toNat rest
  let kind ← scanKind st.progressive n.toNat ss.toNat se.toNat (a.toNat / 16) (a.toNat % 16)
  let mut quants := latched
  let mut found : List ScanComp := []
  for (id, t) in picks do
    let some i := (withOffsets 0 comps).findIdx? (·.1.1 == id) | throw "走査の成分がフレームにない"
    let some ((_, h, v, q), offset) := (withOffsets 0 comps)[i]? | throw "走査の成分がフレームにない"
    if quants[i]!.isNone then
      let some quant := st.quants.lookup q | throw "表がない"
      quants := quants.set! i (some quant)
    -- 使わない表はなくてもよい。使えば「符号表にない符号」になる
    let table (k : Nat) : Huff := (st.huffs.lookup k).getD ⟨[], #[]⟩
    found := found ++ [⟨h, v, offset, ⟨i, table (t / 16), table (16 + t % 16)⟩⟩]
  let perMcu := if found.length = 1 then 1 else (found.map fun c => c.h * c.v).sum
  let blocks ← engine.step kind (st.interval * perMcu) (engine.unstuff file pos) g found blocks
  return { blocks, quants, scans := scans + 1 }

/-- `pos` から、走査とその間の区間を、終わりの印まで順に読む -/
def readScans (engine : Engine) (file : ByteArray) (g : Grid) (comps : List FrameComp) :
    (fuel pos : Nat) → State → Partial → Except String Partial
  | 0, _, _, _ => .error "区間が多すぎる"
  | fuel + 1, pos, st, done =>
    if file.size < pos + 2 then .error "ファイルが途中で終わっている"
    else if file[pos]! ≠ 0xff then .error "マーカーがない"
    else
      let marker := file[pos + 1]!
      if marker = 0xff then readScans engine file g comps fuel (pos + 1) st done
      else if marker = 0xd9 then .ok done
      else if file.size < pos + 4 then .error "ファイルが途中で終わっている"
      else
        let len := nat16 file[pos + 2]! file[pos + 3]!
        let next := pos + 2 + len
        if len < 2 ∨ file.size < next then .error "区間の長さが不正"
        else
          let body := (file.extract (pos + 4) next).data.toList
          if marker = 0xda then
            match stepScan engine file st g comps body next done with
            | .ok done => readScans engine file g comps fuel (scanEnd file (file.size - next) next) st done
            | .error e => .error e
          else match readSegment marker body st with
            | .ok st => readScans engine file g comps fuel next st done
            | .error e => .error e

/-- 走査が何回もあるファイル。`pos` は最初の走査の区間の位置 -/
def readMulti (engine : Engine) (file : ByteArray) (st : State) (f : Frame) (pos : Nat) : Except String Coeffs := do
  -- 成分が 1 つなら、間引きの比には意味がない
  let comps := match f.comps with
    | [(id, _, _, q)] => [(id, 1, 1, q)]
    | comps => comps
  let hmax := comps.foldl (fun m c => max m c.2.1) 1
  let vmax := comps.foldl (fun m c => max m c.2.2.1) 1
  let per := (comps.map fun c => c.2.1 * c.2.2.1).sum
  let g : Grid := ⟨f.width, f.height, hmax, vmax, per⟩
  let empty := Array.replicate (g.across * g.down * per) (Array.replicate 64 (0 : Int))
  let done ← readScans engine file g comps file.size pos st ⟨empty, Array.replicate comps.length none, 0⟩
  let comps' ← (comps.zip done.quants.toList).mapM fun ((_, h, v, _), q) =>
    match q with
    | some quant => pure (Component.mk h v quant)
    | none => throw "画像データのない成分がある"
  return { width := f.width, height := f.height, comps := comps',
           rgb := comps.length == 3 && isRgb st (comps.map (·.1)), blocks := done.blocks }

/-- 走査の区間 `body` と、`pos` から始まる画像データ -/
def readImage (engine : Engine) (file : ByteArray) (st : State) (body : List UInt8) (pos : Nat) : Except String Coeffs :=
  match st.frame, body with
  | some f, n :: rest =>
    if st.progressive = true ∨ n.toNat < f.comps.length then
      readMulti engine file st f (pos - (body.length + 4))
    else match readScanComps n.toNat rest with
    | .error e => .error e
    | .ok scan =>
      match resolve st f.comps scan with
      | .error e => .error e
      | .ok found =>
        let found := single found
        let comps := found.map (·.1)
        let (across, down) := mcuCount f.width f.height comps
        match engine.scan (layout found) st.interval (engine.unstuff file pos) (across * down) with
        | .error e => .error e
        | .ok blocks =>
          .ok { width := f.width, height := f.height, comps, rgb := f.comps.length == 3 && isRgb st (f.comps.map (·.1)), blocks }
  | none, _ => .error "フレームがない"
  | _, [] => .error "走査の指定が不正"

/-- `pos` から区間を順に読む。`fuel` は区間の数の上限 -/
def readSegments (engine : Engine) (file : ByteArray) : (fuel pos : Nat) → State → Except String Coeffs
  | 0, _, _ => .error "区間が多すぎる"
  | fuel + 1, pos, st =>
    if file.size < pos + 4 then .error "ファイルが途中で終わっている"
    else if file[pos]! ≠ 0xff then .error "マーカーがない"
    else
      let marker := file[pos + 1]!
      if marker = 0xff then readSegments engine file fuel (pos + 1) st
      else if marker = 0xd9 then .error "画像データがない"
      else
        let len := nat16 file[pos + 2]! file[pos + 3]!
        if len < 2 ∨ file.size < pos + 2 + len then .error "区間の長さが不正"
        else
          let body := (file.extract (pos + 4) (pos + 2 + len)).data.toList
          if marker = 0xda then readImage engine file st body (pos + 2 + len)
          else match readSegment marker body st with
            | .ok st => readSegments engine file fuel (pos + 2 + len) st
            | .error e => .error e

def parseWith (engine : Engine) (file : ByteArray) : Except String Coeffs :=
  if 2 ≤ file.size ∧ file[0]! = 0xff ∧ file[1]! = 0xd8 then readSegments engine file file.size 2 {}
  else .error "JPEG ではない"

/-- ファイルから係数を取り出す -/
def parse (file : ByteArray) : Except String Coeffs := parseWith plain file

/-! ## DCT

libjpeg の `jfdctint.c` と `jidctint.c`（Loeffler、Ligtenberg、Moschytz の方法）と同じ計算。
定数は 2^13 倍。結果は、順変換が 8 倍、逆変換が等倍。 -/

/-- ジグザグ順の k 番目の係数が、行ごとに並べたときに何番目か -/
def zigzag : Array Nat := #[
  0, 1, 8, 16, 9, 2, 3, 10, 17, 24, 32, 25, 18, 11, 4, 5, 12, 19, 26, 33, 40, 48, 41, 34, 27, 20, 13, 6,
  7, 14, 21, 28, 35, 42, 49, 56, 57, 50, 43, 36, 29, 22, 15, 23, 30, 37, 44, 51, 58, 59, 52, 45, 38, 31,
  39, 46, 53, 60, 61, 54, 47, 55, 62, 63]

/-- 2^n で割って丸める -/
@[inline] def descale (x : Int) (half : Int) : Int := (x + half) / (2 * half)

/-- `at_` から `step` おきの 8 個を変換する。`first` は 1 回目（行）かどうか -/
def fdct8 (d : Array Int) (at_ step : Nat) (first : Bool) : Array Int :=
  let x (i : Nat) := d[at_ + i * step]!
  let t0 := x 0 + x 7; let t7 := x 0 - x 7
  let t1 := x 1 + x 6; let t6 := x 1 - x 6
  let t2 := x 2 + x 5; let t5 := x 2 - x 5
  let t3 := x 3 + x 4; let t4 := x 3 - x 4
  let t10 := t0 + t3; let t13 := t0 - t3
  let t11 := t1 + t2; let t12 := t1 - t2
  let half : Int := if first then 1024 else 16384
  let even (v : Int) := if first then v * 4 else descale v 2
  let z := (t12 + t13) * 4433
  let z5 := (t4 + t6 + t5 + t7) * 9633
  let z1 := (t4 + t7) * -7373
  let z2 := (t5 + t6) * -20995
  let z3 := (t4 + t6) * -16069 + z5
  let z4 := (t5 + t7) * -3196 + z5
  let put (d : Array Int) (i : Nat) (v : Int) := d.set! (at_ + i * step) v
  let d := put d 0 (even (t10 + t11))
  let d := put d 4 (even (t10 - t11))
  let d := put d 2 (descale (z + t13 * 6270) half)
  let d := put d 6 (descale (z - t12 * 15137) half)
  let d := put d 7 (descale (t4 * 2446 + z1 + z3) half)
  let d := put d 5 (descale (t5 * 16819 + z2 + z4) half)
  let d := put d 3 (descale (t6 * 25172 + z2 + z3) half)
  put d 1 (descale (t7 * 12299 + z1 + z4) half)

def fdct (d : Array Int) : Array Int :=
  let d := (List.range 8).foldl (fun d i => fdct8 d (8 * i) 1 true) d
  (List.range 8).foldl (fun d i => fdct8 d i 8 false) d

def idct8 (d : Array Int) (at_ step : Nat) (half : Int) : Array Int :=
  let x (i : Nat) := d[at_ + i * step]!
  let x2 := x 2; let x6 := x 6
  let z := (x2 + x6) * 4433
  let t2 := z - x6 * 15137
  let t3 := z + x2 * 6270
  let x0 := x 0; let x4 := x 4
  let t0 := (x0 + x4) * 8192
  let t1 := (x0 - x4) * 8192
  let e0 := t0 + t3; let e3 := t0 - t3
  let e1 := t1 + t2; let e2 := t1 - t2
  let a := x 7; let b := x 5; let c := x 3; let e := x 1
  let z5 := (a + c + b + e) * 9633
  let z1 := (a + e) * -7373
  let z2 := (b + c) * -20995
  let z3 := (a + c) * -16069 + z5
  let z4 := (b + e) * -3196 + z5
  let o3 := a * 2446 + z1 + z3
  let o2 := b * 16819 + z2 + z4
  let o1 := c * 25172 + z2 + z3
  let o0 := e * 12299 + z1 + z4
  let put (d : Array Int) (i : Nat) (v : Int) := d.set! (at_ + i * step) (descale v half)
  let d := put d 0 (e0 + o0)
  let d := put d 7 (e0 - o0)
  let d := put d 1 (e1 + o1)
  let d := put d 6 (e1 - o1)
  let d := put d 2 (e2 + o2)
  let d := put d 5 (e2 - o2)
  let d := put d 3 (e3 + o3)
  put d 4 (e3 - o3)

def idct (d : Array Int) : Array Int :=
  let d := (List.range 8).foldl (fun d i => idct8 d i 8 1024) d
  (List.range 8).foldl (fun d i => idct8 d (8 * i) 1 131072) d

/-! ## 係数から画素へ -/

@[inline] def clamp8 (v : Int) : UInt8 := if v < 0 then 0 else if 255 < v then 255 else v.toNat.toUInt8

/-- 1 成分の画素の面。`stride` は 1 行のバイト数、`width` と `height` は意味のある範囲 -/
structure Plane where
  data : ByteArray
  stride : Nat
  width : Nat
  height : Nat

def Plane.at (p : Plane) (x y : Nat) : Nat := p.data[y * p.stride + x]!.toNat

/-- 1 つの成分を画素に戻す。`offset` は MCU の中でこの成分が始まる番号、`per` は 1 つの MCU のブロック数 -/
def renderPlane (c : Coeffs) (comp : Component) (offset per : Nat) : Plane := Id.run do
  let (across, down) := mcuCount c.width c.height c.comps
  let stride := across * comp.h * 8
  let mut data : ByteArray := ⟨Array.replicate (stride * (down * comp.v * 8)) 0⟩
  for my in [0:down] do
    for mx in [0:across] do
      for j in [0:comp.v] do
        for i in [0:comp.h] do
          let block := c.blocks[(my * across + mx) * per + offset + j * comp.h + i]!
          let mut d : Array Int := Array.replicate 64 0
          for k in [0:64] do
            let v := block[k]!
            if v != 0 then d := d.set! zigzag[k]! (v * comp.quant[k]!)
          let px := idct d
          let start := (my * comp.v + j) * 8 * stride + (mx * comp.h + i) * 8
          for y in [0:8] do
            for x in [0:8] do
              data := data.set! (start + y * stride + x) (clamp8 (px[8 * y + x]! + 128))
  return { data, stride,
           width := ceilDiv (c.width * comp.h) (maxOf (·.h) c.comps),
           height := ceilDiv (c.height * comp.v) (maxOf (·.v) c.comps) }

/-- 隣の番号。奇数の画素は次、偶数の画素は前。端では自分 -/
@[inline] def neighbor (x size : Nat) : Nat := if x % 2 = 0 then x / 2 - 1 else min (x / 2 + 1) (size - 1)

/-- 画像の (x, y) での値。半分に間引いた成分は、近い画素 3、遠い画素 1 の重みで補間する -/
def Plane.sample (p : Plane) (comp : Component) (hmax vmax x y : Nat) : Nat :=
  let halfH := hmax = 2 * comp.h
  let halfV := vmax = 2 * comp.v
  if hmax = comp.h ∧ vmax = comp.v then p.at x y
  else if halfH ∧ vmax = comp.v ∧ 2 < p.width then
    (3 * p.at (x / 2) y + p.at (neighbor x p.width) y + 1 + x % 2) / 4
  else if halfH ∧ halfV ∧ 2 < p.width then
    let far := neighbor y p.height
    let column (x : Nat) := 3 * p.at x (y / 2) + p.at x far
    (3 * column (x / 2) + column (neighbor x p.width) + 8 - x % 2) / 16
  else if hmax = comp.h ∧ halfV then
    (3 * p.at x (y / 2) + p.at x (neighbor y p.height) + 1 + y % 2) / 4
  else p.at (x * comp.h / hmax) (y * comp.v / vmax)

/-- 係数から画像を作る。A は 255 -/
def render (c : Coeffs) : Image := Id.run do
  let hmax := maxOf (·.h) c.comps
  let vmax := maxOf (·.v) c.comps
  let per := (c.comps.map fun k => k.h * k.v).sum
  let mut planes : Array (Plane × Component) := #[]
  let mut offset := 0
  for comp in c.comps do
    planes := planes.push (renderPlane c comp offset per, comp)
    offset := offset + comp.h * comp.v
  let mut rgba := ByteArray.emptyWithCapacity (c.width * c.height * 4)
  match planes with
  | #[(p0, c0), (p1, c1), (p2, c2)] =>
    for y in [0:c.height] do
      for x in [0:c.width] do
        let a := p0.sample c0 hmax vmax x y
        let b := p1.sample c1 hmax vmax x y
        let d := p2.sample c2 hmax vmax x y
        if c.rgb then
          rgba := rgba.push a.toUInt8 |>.push b.toUInt8 |>.push d.toUInt8 |>.push 255
        else
          let l : Int := a
          let cb : Int := (b : Int) - 128
          let cr : Int := (d : Int) - 128
          rgba := rgba.push (clamp8 (l + (91881 * cr + 32768) / 65536))
            |>.push (clamp8 (l + (-22554 * cb - 46802 * cr + 32768) / 65536))
            |>.push (clamp8 (l + (116130 * cb + 32768) / 65536)) |>.push 255
  | #[(p0, _)] =>
    for y in [0:c.height] do
      for x in [0:c.width] do
        let g := (p0.at x y).toUInt8
        rgba := rgba.push g |>.push g |>.push g |>.push 255
  | _ => pure ()
  return { width := c.width, height := c.height, rgba }

def decode (file : ByteArray) : Except String Image :=
  match parse file with
  | .ok c => .ok (render c)
  | .error e => .error e

/-! ## 画素から係数へ -/

/-- 規格の付属書 K.1 の量子化表（ジグザグ順） -/
def lumaQuant : List Nat := [
  16, 11, 12, 14, 12, 10, 16, 14, 13, 14, 18, 17, 16, 19, 24, 40, 26, 24, 22, 22, 24, 49, 35, 37, 29, 40, 58, 51,
  61, 60, 57, 51, 56, 55, 64, 72, 92, 78, 64, 68, 87, 69, 55, 56, 80, 109, 81, 87, 95, 98, 103, 104, 103, 62, 77, 113,
  121, 112, 100, 120, 92, 101, 103, 99]

def chromaQuant : List Nat := [
  17, 18, 18, 24, 21, 24, 47, 26, 26, 47, 99, 66, 56, 66, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99,
  99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99,
  99, 99, 99, 99, 99, 99, 99, 99]

/-- 品質 1〜100 に合わせて表を伸び縮みさせる。libjpeg と同じ式 -/
def scaleQuant (quality : Nat) (base : List Nat) : Array Nat :=
  let q := max 1 (min quality 100)
  let scale := if q < 50 then 5000 / q else 200 - 2 * q
  (base.map fun b => max 1 (min ((b * scale + 50) / 100) 255)).toArray

def clampInt (lo hi v : Int) : Int := max lo (min v hi)

/-- `d` で割って、近い方の整数に丸める。ちょうど中間は 0 から遠い方 -/
def roundDiv (v : Int) (d : Nat) : Int :=
  let n : Int := ((v.natAbs + d / 2) / d : Nat)
  if v < 0 then -n else n

/-- 変換した係数（8 倍）を量子化して、ジグザグ順に並べる -/
def quantize (quant : Array Nat) (d : Array Int) : Array Int :=
  Array.ofFn (n := 64) fun k =>
    let v := roundDiv d[zigzag[k.val]!]! (8 * quant[k.val]!)
    if k.val = 0 then clampInt (-1024) 1023 v else clampInt (-1023) 1023 v

/-- ブロック (bx, by_) の係数。`sample` は画素の値を返す -/
def analyzeBlock (sample : Nat → Nat → Nat) (quant : Array Nat) (bx by_ : Nat) : Array Int :=
  quantize quant (fdct (Array.ofFn (n := 64) fun i =>
    (sample (8 * bx + i.val % 8) (8 * by_ + i.val / 8) : Int) - 128))

/-- 画像の外にあるブロック。前のブロックと同じ明るさにすると、ほとんどビットを使わない -/
def dummyBlock (prev : Array Int) : Array Int := Array.ofFn (n := 64) fun k => if k.val = 0 then prev[0]! else 0

/-- 画像の RGB を Y, Cb, Cr の面にする -/
def toYcc (img : Image) : Plane × Plane × Plane := Id.run do
  let n := img.width * img.height
  let mut ys := ByteArray.emptyWithCapacity n
  let mut cbs := ByteArray.emptyWithCapacity n
  let mut crs := ByteArray.emptyWithCapacity n
  for i in [0:n] do
    let r : Int := img.rgba[4 * i]!.toNat
    let g : Int := img.rgba[4 * i + 1]!.toNat
    let b : Int := img.rgba[4 * i + 2]!.toNat
    ys := ys.push (clamp8 ((19595 * r + 38470 * g + 7471 * b + 32768) / 65536))
    cbs := cbs.push (clamp8 ((-11059 * r - 21709 * g + 32768 * b + 8421375) / 65536))
    crs := crs.push (clamp8 ((32768 * r - 27439 * g - 5329 * b + 8421375) / 65536))
  let plane (data : ByteArray) : Plane := ⟨data, img.width, img.width, img.height⟩
  return (plane ys, plane cbs, plane crs)

/-- 画像の外は、端の画素を延ばす -/
def Plane.extended (p : Plane) (x y : Nat) : Nat := p.at (min x (p.width - 1)) (min y (p.height - 1))

/-- 縦横を半分にした面の値。4 画素の平均で、端数の足し方は列ごとに 1 と 2 を交互にする。
画像の下は、libjpeg に合わせて、半分にした後の最後の行を延ばす -/
def Plane.halved (p : Plane) (x y : Nat) : Nat :=
  let y := min y ((p.height - 1) / 2)
  (p.extended (2 * x) (2 * y) + p.extended (2 * x + 1) (2 * y) + p.extended (2 * x) (2 * y + 1) +
    p.extended (2 * x + 1) (2 * y + 1) + 1 + x % 2) / 4

/-- MCU (mx, my) のブロック -/
def analyzeMcu (subsample : Bool) (ys cbs crs : Plane) (luma chroma : Array Nat) (mx my : Nat) :
    List (Array Int) :=
  if subsample then
    let inside (bx by_ : Nat) (prev : Array Int) :=
      if 8 * bx < ys.width ∧ 8 * by_ < ys.height then analyzeBlock ys.extended luma bx by_
      else dummyBlock prev
    let y0 := analyzeBlock ys.extended luma (2 * mx) (2 * my)
    let y1 := inside (2 * mx + 1) (2 * my) y0
    let y2 := inside (2 * mx) (2 * my + 1) y1
    let y3 := inside (2 * mx + 1) (2 * my + 1) y2
    [y0, y1, y2, y3, analyzeBlock cbs.halved chroma mx my, analyzeBlock crs.halved chroma mx my]
  else
    [analyzeBlock ys.extended luma mx my, analyzeBlock cbs.extended chroma mx my,
      analyzeBlock crs.extended chroma mx my]

/-- 画像を量子化した係数にする。情報が失われるのはここ -/
def analyze (img : Image) (quality : Nat) (subsample : Bool) : Coeffs :=
  let luma := scaleQuant quality lumaQuant
  let chroma := scaleQuant quality chromaQuant
  let s := if subsample then 2 else 1
  let comps := [⟨s, s, luma⟩, ⟨1, 1, chroma⟩, ⟨1, 1, chroma⟩]
  let (across, down) := mcuCount img.width img.height comps
  let (ys, cbs, crs) := toYcc img
  { width := img.width, height := img.height, comps, rgb := false,
    blocks := ((List.range (across * down)).flatMap fun m =>
      analyzeMcu subsample ys cbs crs luma chroma (m % across) (m / across)).toArray }

/-- 書き出せない理由 -/
def encodeError (img : Image) : Option String :=
  if img.width = 0 ∨ img.height = 0 ∨ 65535 < img.width ∨ 65535 < img.height ∨
      Png.maxPixels < img.width * img.height then some "画像の大きさが範囲外"
  else if img.rgba.size ≠ img.width * img.height * 4 then some "画素データの長さが合わない"
  else none

/-- 画像をベースラインの JPEG にする。`quality` は 1〜100、`subsample` は色差を縦横半分にするか -/
def encode (img : Image) (quality : Nat := 90) (subsample : Bool := false) : Except String ByteArray :=
  match encodeError img with
  | some e => .error e
  | none => .ok (write (analyze img quality subsample))

end Hlang.Jpeg
