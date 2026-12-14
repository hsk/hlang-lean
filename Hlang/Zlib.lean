/-!
zlib 形式（RFC 1950）と DEFLATE（RFC 1951）の圧縮と展開。外部ライブラリなし。

* `compress`: LZ77（ハッシュチェーン）。ブロックごとに無圧縮・固定・動的ハフマンから短いものを選ぶ
* `decompress`: 3 種類のブロックすべてを展開し、Adler-32 を確かめる
-/

namespace Hlang.Zlib

/-! ## 共通 -/

/-- 位置 `i` から `n` バイトを Adler-32 の 2 つの和に足し込み、値にする -/
def adlerFrom (b : ByteArray) : (i n : Nat) → (s1 s2 : UInt32) → UInt32
  | _, 0, s1, s2 => (s2 <<< 16) ||| s1
  | i, n + 1, s1, s2 =>
    let s1 := (s1 + b[i]!.toUInt32) % 65521
    adlerFrom b (i + 1) n s1 ((s2 + s1) % 65521)

def adler32 (b : ByteArray) : UInt32 := adlerFrom b 0 b.size 1 0

def be32 (b : ByteArray) (i : Nat) : Nat :=
  b[i]!.toNat <<< 24 ||| b[i+1]!.toNat <<< 16 ||| b[i+2]!.toNat <<< 8 ||| b[i+3]!.toNat

def pushBe32 (b : ByteArray) (v : UInt32) : ByteArray :=
  b.push (v >>> 24).toUInt8 |>.push (v >>> 16).toUInt8 |>.push (v >>> 8).toUInt8 |>.push v.toUInt8

/-! ## DEFLATE の表（RFC 1951） -/

def lenBase : Array Nat := #[3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258]
def lenExtra : Array Nat := #[0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0]
def distBase : Array Nat := #[1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577]
def distExtra : Array Nat := #[0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13]

/-- 固定ハフマン符号の、リテラル／長さ側の符号長 -/
def fixedLitLengths : Array Nat :=
  Array.ofFn (n := 288) fun i =>
    if i.val < 144 then 8 else if i.val < 256 then 9 else if i.val < 280 then 7 else 8

def fixedDistLengths : Array Nat := Array.replicate 30 5
/-- 符号長の符号長を並べる順 -/
def codeOrder : Array Nat := #[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15]

/-! ## 展開 -/

structure Bits where
  data : ByteArray
  pos : Nat := 0  -- ビット単位

abbrev M := StateT Bits (Except String)

def bit : M Nat := fun s =>
  if s.pos / 8 < s.data.size then
    .ok ((s.data[s.pos / 8]!.toNat >>> (s.pos % 8)) &&& 1, { s with pos := s.pos + 1 })
  else .error "圧縮データが途中で終わっている"

/-- `n` ビットを、下位から順に読む -/
def bits : Nat → M Nat
  | 0 => pure 0
  | n + 1 => do
    let b ← bit
    let rest ← bits n
    return b + 2 * rest

/-- `back` バイト前から `len` バイトを、1 バイトずつ写す -/
def copyBack (out : ByteArray) (back : Nat) : Nat → ByteArray
  | 0 => out
  | len + 1 => copyBack (out.push out[out.size - back]!) back len

/-- 正準ハフマン符号: 長さごとの個数と、符号順に並べた記号 -/
structure Huff where
  count : Array Nat
  symbol : Array Nat

def Huff.build (lengths : Array Nat) : Huff := Id.run do
  let mut count := Array.replicate 16 0
  let mut symbol := #[]
  for len in [1:16] do
    for s in [0:lengths.size] do
      if lengths[s]! == len then
        count := count.modify len (· + 1)
        symbol := symbol.push s
  return { count, symbol }

/-- 長さ `len` 以降の符号を 1 ビットずつ読み進める。`fuel` は残りの長さの数 -/
def Huff.walk (h : Huff) : (fuel len code first index : Nat) → M Nat
  | 0, _, _, _, _ => throw "ハフマン符号が不正"
  | fuel + 1, len, code, first, index => do
    let code := code ||| (← bit)
    let n := h.count[len]!
    if code < first + n then return h.symbol[index + code - first]!
    else h.walk fuel (len + 1) (code <<< 1) ((first + n) <<< 1) (index + n)

def Huff.decode (h : Huff) : M Nat := h.walk 15 1 0 0 0

/-- 符号長の符号長を `n` 個読む。`i` は `codeOrder` の位置 -/
def readCodeLengths : (n i : Nat) → Array Nat → M (Array Nat)
  | 0, _, acc => pure acc
  | n + 1, i, acc => do
    let v ← bits 3
    readCodeLengths n (i + 1) (acc.set! codeOrder[i]! v)

/-- 符号長の記号 `s` に続く追加ビットの数 -/
def extraBits (s : Nat) : Nat :=
  if s < 16 then 0 else if s = 16 then 2 else if s = 17 then 3 else 7

/-- 記号 `s` と追加ビットの値 `v` の分だけ、符号長を足す -/
def stepRun (acc : Array Nat) (s v : Nat) : Option (Array Nat) :=
  if s < 16 then some (acc.push s)
  else if s = 16 then
    if acc.size = 0 then none else some (acc ++ Array.replicate (v + 3) acc.back!)
  else if s = 17 then some (acc ++ Array.replicate (v + 3) 0)
  else some (acc ++ Array.replicate (v + 11) 0)

/-- 符号長が `total` 個になるまで読む -/
def readLengths (h : Huff) (total : Nat) : (fuel : Nat) → Array Nat → M (Array Nat)
  | 0, acc => pure acc
  | fuel + 1, acc =>
    if acc.size < total then do
      let s ← h.decode
      let v ← bits (extraBits s)
      match stepRun acc s v with
      | some next => readLengths h total fuel next
      | none => throw "符号長の繰り返しが不正"
    else pure acc

def dynamicTables : M (Huff × Huff) := do
  let nlit := (← bits 5) + 257
  let ndist := (← bits 5) + 1
  let ncode := (← bits 4) + 4
  let codeLengths ← readCodeLengths ncode 0 (Array.replicate 19 0)
  let lengths ← readLengths (Huff.build codeLengths) (nlit + ndist) (nlit + ndist) #[]
  if lengths.size ≠ nlit + ndist then throw "符号長の個数が合わない"
  else pure (Huff.build (lengths.extract 0 nlit), Huff.build (lengths.extract nlit lengths.size))

/-- 無圧縮の `n` バイトを読む -/
def readBytes : Nat → ByteArray → M ByteArray
  | 0, out => pure out
  | n + 1, out => do
    let v ← bits 8
    readBytes n (out.push v.toUInt8)

/-- 次のバイト境界まで読み飛ばす -/
def skipToByte : M Unit := modify fun s => { s with pos := (s.pos + 7) / 8 * 8 }

/-- 無圧縮ブロックを展開する -/
def inflateStored (limit : Nat) (out : ByteArray) : M ByteArray := do
  skipToByte
  let len ← bits 16
  let nlen ← bits 16
  if len + nlen ≠ 0xffff then throw "無圧縮ブロックの長さが不正"
  else if out.size + len > limit then throw "展開後のデータが大きすぎる"
  else readBytes len out

/-- ハフマン符号のブロックの中身を、終端記号まで展開する。`fuel` は読む記号数の上限 -/
def inflateCodes (lit dist : Huff) (limit : Nat) : (fuel : Nat) → ByteArray → M ByteArray
  | 0, _ => throw "記号が多すぎる"
  | fuel + 1, out => do
    let s ← lit.decode
    if s < 256 then
      if out.size ≥ limit then throw "展開後のデータが大きすぎる"
      else inflateCodes lit dist limit fuel (out.push s.toUInt8)
    else if s = 256 then return out
    else if s - 257 ≥ lenBase.size then throw "長さ符号が不正"
    else
      let extra ← bits lenExtra[s - 257]!
      let len := lenBase[s - 257]! + extra
      let d ← dist.decode
      if d ≥ distBase.size then throw "距離符号が不正"
      else
        let extra ← bits distExtra[d]!
        let back := distBase[d]! + extra
        if back > out.size then throw "距離が大きすぎる"
        else if out.size + len > limit then throw "展開後のデータが大きすぎる"
        else inflateCodes lit dist limit fuel (copyBack out back len)

/-- 最後のブロックまで展開する。`codeFuel` は 1 ブロックの記号数の上限 -/
def inflateBlocks (limit codeFuel : Nat) : (fuel : Nat) → ByteArray → M ByteArray
  | 0, _ => throw "ブロックが多すぎる"
  | fuel + 1, out => do
    let final ← bit
    let type ← bits 2
    let out ←
      if type = 0 then inflateStored limit out
      else if type = 3 then throw "ブロック形式が不正"
      else
        let (lit, dist) ←
          if type = 1 then pure (Huff.build fixedLitLengths, Huff.build fixedDistLengths)
          else dynamicTables
        inflateCodes lit dist limit codeFuel out
    if final = 1 then return out
    else inflateBlocks limit codeFuel fuel out

/-- DEFLATE を展開する。出力が `limit` を超えたら失敗する -/
def inflate (limit : Nat) : M ByteArray := do
  -- 記号もブロックも 1 ビット以上読むので、ビット数より多くは現れない
  let fuel := (← get).data.size * 8 + 1
  inflateBlocks limit fuel fuel .empty

/-- zlib 形式を展開する。出力が `limit` バイトを超えたら失敗する -/
def decompress (z : ByteArray) (limit : Nat) : Except String ByteArray := do
  if z.size < 6 then throw "zlib データが短すぎる"
  let cmf := z[0]!.toNat
  let flg := z[1]!.toNat
  if cmf % 16 != 8 || (cmf * 256 + flg) % 31 != 0 || flg &&& 0x20 != 0 then throw "zlib ヘッダが不正"
  let (out, s) ← (inflate limit).run { data := z, pos := 16 }
  let tail := (s.pos + 7) / 8
  if tail + 4 > z.size then throw "Adler-32 がない"
  if be32 z tail != (adler32 out).toNat then throw "Adler-32 が一致しない"
  return out

/-! ## 圧縮 -/

structure Writer where
  out : ByteArray
  acc : Nat := 0
  n : Nat := 0

/-- たまった 8 ビット以上を、バイトとして書き出す -/
def Writer.drain (out : ByteArray) (acc n : Nat) : Writer :=
  if 8 ≤ n then Writer.drain (out.push acc.toUInt8) (acc >>> 8) (n - 8)
  else { out, acc, n }
termination_by n

/-- `value` の下位 `len` ビットを書く。`value < 2 ^ len` であること -/
def Writer.put (w : Writer) (value len : Nat) : Writer :=
  Writer.drain w.out (w.acc ||| (value <<< w.n)) (w.n + len)

/-- ハフマン符号は上位ビットから書く -/
private def Writer.putCode (w : Writer) (code len : Nat) : Writer := Id.run do
  let mut r := 0
  for i in [0:len] do
    r := (r <<< 1) ||| ((code >>> i) &&& 1)
  return w.put r len

/-- 次のバイト境界まで 0 を書く -/
def Writer.align (w : Writer) : Writer :=
  if w.n == 0 then w else w.put 0 (8 - w.n)

/-! ### ハフマン符号を作る -/

/-- 出現回数から、長さが `limit` 以下の符号長を作る。超えたら回数をならして作り直す -/
private partial def codeLengths (freq : Array Nat) (limit : Nat) : Array Nat := Id.run do
  let mut leaves : Array (Nat × Nat) := #[]  -- (回数, 記号)
  for h : i in [0:freq.size] do
    if freq[i] > 0 then leaves := leaves.push (freq[i], i)
  let mut lengths := Array.replicate freq.size 0
  if leaves.size < 2 then
    for (_, s) in leaves do lengths := lengths.set! s 1
    return lengths
  leaves := leaves.qsort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)
  -- 葉の列と、作った節の列は、どちらも軽い順。先頭の軽い方を2つずつまとめる
  let n := leaves.size
  let mut weight := leaves.map (·.1)
  let mut parent := Array.replicate (2 * n - 1) 0
  let mut leaf := 0
  let mut node := n
  for next in [n:2 * n - 1] do
    let mut sum := 0
    for _ in [0:2] do
      if leaf < n && (node ≥ next || weight[leaf]! ≤ weight[node]!) then
        sum := sum + weight[leaf]!
        parent := parent.set! leaf next
        leaf := leaf + 1
      else
        sum := sum + weight[node]!
        parent := parent.set! node next
        node := node + 1
    weight := weight.push sum
  let mut depth := Array.replicate (2 * n - 1) 0
  for k in [0:2 * n - 2] do
    let i := 2 * n - 3 - k
    depth := depth.set! i (depth[parent[i]!]! + 1)
  for h : i in [0:n] do
    if depth[i]! > limit then
      return codeLengths (freq.map fun f => if f == 0 then 0 else f / 2 + 1) limit
    lengths := lengths.set! leaves[i]!.2 depth[i]!
  return lengths

/-- 符号長から正準ハフマン符号を作る。下位ビットから書けるように反転しておく -/
def canonical (lengths : Array Nat) : Array Nat := Id.run do
  let mut codes := Array.replicate lengths.size 0
  let mut code := 0
  for len in [1:16] do
    for h : s in [0:lengths.size] do
      if lengths[s] == len then
        let mut r := 0
        for i in [0:len] do
          r := (r <<< 1) ||| ((code >>> i) &&& 1)
        codes := codes.set! s r
        code := code + 1
    code := code <<< 1
  return codes

/-! ### 一致を探す -/

/-- `back == 0` はリテラル `len`、それ以外は長さと距離 -/
structure Token where
  len : Nat
  back : Nat
  deriving Inhabited

/-- 同じ 3 バイトのハッシュを持つ位置をたどる回数 -/
def maxChain : Nat := 128

/-- 位置 `i` と `d` バイト前が、何バイト続けて一致するか（`max` まで） -/
def matchLen (data : ByteArray) (i d max l : Nat) : Nat :=
  if l < max ∧ data[i + l]! = data[i + l - d]! then matchLen data i d max (l + 1) else l
termination_by max - l

/-- 候補を新しい順にたどり、一番長い一致 `(長さ, 距離)` を返す -/
def findMatch (data : ByteArray) (prev : Array Nat) (i max : Nat) :
    (fuel cand len back : Nat) → Nat × Nat
  | 0, _, len, back => (len, back)
  | fuel + 1, cand, len, back =>
    let d := i - (cand - 1)
    if cand = 0 ∨ d = 0 ∨ d > 32768 ∨ len = max then (len, back)
    else
      let l := matchLen data i d max 0
      let older := prev[(cand - 1) % 32768]!
      findMatch data prev i max fuel (if older < cand then older else 0)
        (if l > len then l else len) (if l > len then d else back)

structure Lz where
  head : Array Nat  -- 位置 + 1。0 はなし
  prev : Array Nat  -- 同じハッシュの、1つ前の位置 + 1
  tokens : Array Token
  skip : Nat        -- 直前の一致に含まれ、登録だけする残りのバイト数

/-- 位置 `i` から 3 バイトのハッシュ。3 バイト残っていなければ使わない値（0） -/
def hash3 (data : ByteArray) (i : Nat) : Nat :=
  if i + 2 < data.size then
    (data[i]!.toNat * 1024 ^^^ data[i+1]!.toNat * 32 ^^^ data[i+2]!.toNat) % 32768
  else 0

def lzStep (data : ByteArray) (st : Lz) (i : Nat) : Lz :=
  let ⟨head, prev, tokens, skip⟩ := st
  let hashable := i + 2 < data.size
  let h := hash3 data i
  let found :=
    if hashable ∧ skip = 0 then
      findMatch data prev i (min 258 (data.size - i)) maxChain head[h]! 0 0
    else (0, 0)
  let prev := if hashable then prev.set! (i % 32768) head[h]! else prev
  let head := if hashable then head.set! h (i + 1) else head
  if skip > 0 then ⟨head, prev, tokens, skip - 1⟩
  else if found.1 ≥ 3 then ⟨head, prev, tokens.push ⟨found.1, found.2⟩, found.1 - 1⟩
  else ⟨head, prev, tokens.push ⟨data[i]!.toNat, 0⟩, 0⟩

def lzInit : Lz := ⟨Array.replicate 32768 0, Array.replicate 32768 0, #[], 0⟩

def tokenize (data : ByteArray) : Array Token :=
  ((List.range data.size).foldl (lzStep data) lzInit).tokens

/-- トークン 1 つを展開する。展開側と同じ `copyBack` を使う -/
def expandToken (out : ByteArray) (t : Token) : ByteArray :=
  if t.back = 0 then out.push t.len.toUInt8 else copyBack out t.back t.len

/-! ### ブロックを書く -/

/-- `base` の `i` 番目以下で、値が `v` 以下の最後の添字 -/
def codeFrom (base : Array Nat) (v : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => if base[i + 1]! > v then codeFrom base v i else i + 1

/-- `base` の中で `v` 以下の最後の添字 -/
def codeFor (base : Array Nat) (v : Nat) : Nat := codeFrom base v (base.size - 1)

/-- トークン 1 つを書く。`lit`, `dist` は符号、`litLen`, `distLen` は符号長 -/
def writeToken (lit litLen dist distLen : Array Nat) (w : Writer) (t : Token) : Writer :=
  if t.back = 0 then w.put lit[t.len]! litLen[t.len]!
  else
    let i := codeFor lenBase t.len
    let d := codeFor distBase t.back
    w.put lit[257 + i]! litLen[257 + i]!
      |>.put (t.len - lenBase[i]!) lenExtra[i]!
      |>.put dist[d]! distLen[d]!
      |>.put (t.back - distBase[d]!) distExtra[d]!

/-! ### 表の検査 -/

/-- `v` の下位 `n` ビットを、下位から順に並べる -/
def natBits (v n : Nat) : List Bool := (List.range n).map v.testBit

/-- `Huff.walk` を、ビットのリストの上で動かしたもの -/
def pureWalk (h : Huff) : (fuel len code first index : Nat) → List Bool → Option (Nat × List Bool)
  | 0, _, _, _, _, _ => none
  | _ + 1, _, _, _, _, [] => none
  | fuel + 1, len, code, first, index, b :: l =>
    let code := code ||| b.toNat
    let n := h.count[len]!
    if code < first + n then some (h.symbol[index + code - first]!, l)
    else pureWalk h fuel (len + 1) (code <<< 1) ((first + n) <<< 1) (index + n) l

/-- 符号長のあるすべての記号で、符号語がその記号に復号されるか -/
def codeOk (lengths : Array Nat) : Bool :=
  let h := Huff.build lengths
  let codes := canonical lengths
  (List.range lengths.size).all fun s =>
    lengths[s]! == 0 ||
      (decide (codes[s]! < 2 ^ lengths[s]!) &&
        pureWalk h 15 1 0 0 0 (natBits codes[s]! lengths[s]!) == some (s, []))

/-! ### 仕様（RFC 1951）どおりの符号かの検査

`Hlang.DeflateSpec` の定義と同じ形の計算で、`canonical` の結果を確かめる。証明はこの検査を使う -/

def rfcFirst (lengths : List Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (rfcFirst lengths n + if n = 0 then 0 else lengths.count n) * 2

def rfcOk (lengths : Array Nat) : Bool :=
  let l := lengths.toList
  let codes := canonical lengths
  l.all (· ≤ 15) &&
  (List.range' 1 15).all (fun n => rfcFirst l n + l.count n ≤ 2 ^ n) &&
  (List.range lengths.size).all fun s =>
    let n := lengths[s]!
    n == 0 || decide (natBits codes[s]! n = (natBits (rfcFirst l n + (l.take s).count n) n).reverse)

/-- 記号 `s` に符号があるか -/
def symOk (lengths : Array Nat) (s : Nat) : Bool := s < lengths.size && 0 < lengths[s]!

/-- トークンを書くのに使う記号に、すべて符号があるか -/
def tokenCoded (litLen distLen : Array Nat) (t : Token) : Bool :=
  if t.back = 0 then symOk litLen t.len
  else symOk litLen (257 + codeFor lenBase t.len) && symOk distLen (codeFor distBase t.back)

/-! ### ブロックを書く -/

/-- トークンの列と終端記号を書く -/
def writeBody (w : Writer) (litLen distLen : Array Nat) (tokens : Array Token) : Writer :=
  let lit := canonical litLen
  let dist := canonical distLen
  let w := tokens.foldl (writeToken lit litLen dist distLen) w
  w.put lit[256]! litLen[256]!

/-- 符号長の並びを 0〜18 の記号にする。(記号, 追加ビットの値, 追加ビット数) -/
def runLengths (lengths : Array Nat) : Array (Nat × Nat × Nat) := Id.run do
  let mut out := #[]
  let mut i := 0
  while i < lengths.size do
    let v := lengths[i]!
    let mut n := 1
    while i + n < lengths.size && lengths[i + n]! == v do
      n := n + 1
    i := i + n
    if v != 0 then
      out := out.push (v, 0, 0)
      n := n - 1
    while n ≥ 3 do
      if v != 0 then
        let k := min n 6
        out := out.push (16, k - 3, 2)
        n := n - k
      else if n ≥ 11 then
        let k := min n 138
        out := out.push (18, k - 11, 7)
        n := n - k
      else
        out := out.push (17, n - 3, 3)
        n := 0
    for _ in [0:n] do
      out := out.push (v, 0, 0)
  return out

/-- 動的ハフマンのブロックで使う表。`runs` は (記号, 追加ビットの値, 追加ビット数) -/
structure Plan where
  litLen : Array Nat
  distLen : Array Nat
  codeLen : Array Nat
  ncode : Nat
  runs : List (Nat × Nat × Nat)

def makePlan (tokens : Array Token) : Plan := Id.run do
  let mut litFreq := Array.replicate 286 0
  let mut distFreq := Array.replicate 30 0
  for t in tokens do
    if t.back == 0 then
      litFreq := litFreq.modify t.len (· + 1)
    else
      litFreq := litFreq.modify (257 + codeFor lenBase t.len) (· + 1)
      distFreq := distFreq.modify (codeFor distBase t.back) (· + 1)
  litFreq := litFreq.modify 256 (· + 1)
  let litLen := codeLengths litFreq 15
  let distLen := codeLengths distFreq 15
  let mut nlit := 286
  while nlit > 257 && litLen[nlit - 1]! == 0 do nlit := nlit - 1
  let mut ndist := 30
  while ndist > 1 && distLen[ndist - 1]! == 0 do ndist := ndist - 1
  let litLen := litLen.extract 0 nlit
  let distLen := distLen.extract 0 ndist
  let runs := runLengths (litLen ++ distLen)
  let codeFreq := runs.foldl (fun f r => f.modify r.1 (· + 1)) (Array.replicate 19 0)
  let codeLen := codeLengths codeFreq 7
  let mut ncode := 19
  while ncode > 4 && codeLen[codeOrder[ncode - 1]!]! == 0 do ncode := ncode - 1
  return { litLen, distLen, codeLen, ncode, runs := runs.toList }

/-- `runs` を展開側と同じ手順で読むと、`expected` になるか -/
def runsOk (codeLen expected : Array Nat) : List (Nat × Nat × Nat) → Array Nat → Bool
  | [], acc => decide (acc = expected)
  | (s, v, n) :: rest, acc =>
    decide (acc.size < expected.size) && symOk codeLen s && n == extraBits s && decide (v < 2 ^ n) &&
      match stepRun acc s v with
      | some next => runsOk codeLen expected rest next
      | none => false

/-- この表で `tokens` を書いてよいか -/
def planOk (p : Plan) (tokens : Array Token) : Bool :=
  decide (257 ≤ p.litLen.size) && decide (p.litLen.size ≤ 288) &&
  decide (1 ≤ p.distLen.size) && decide (p.distLen.size ≤ 32) &&
  decide (4 ≤ p.ncode) && decide (p.ncode ≤ 19) &&
  (List.range' 0 p.ncode).all (fun i => decide (p.codeLen[codeOrder[i]!]! < 8)) &&
  decide ((List.range' 0 p.ncode).foldl
    (fun a i => a.set! codeOrder[i]! p.codeLen[codeOrder[i]!]!) (Array.replicate 19 0) = p.codeLen) &&
  codeOk p.codeLen && codeOk p.litLen && codeOk p.distLen &&
  symOk p.litLen 256 && tokens.all (tokenCoded p.litLen p.distLen) &&
  runsOk p.codeLen (p.litLen ++ p.distLen) p.runs #[]

/-- 表が仕様どおりに書けるか -/
def rfcPlan (p : Plan) : Bool :=
  rfcOk p.codeLen && rfcOk p.litLen && rfcOk p.distLen && p.codeLen.size == 19 &&
  decide ((List.range 19).map (fun s =>
      ((List.range' 0 p.ncode).map fun i => p.codeLen[codeOrder[i]!]!)[codeOrder.toList.idxOf s]?.getD 0)
    = p.codeLen.toList)

/-- 符号長の記号 1 つと、その追加ビットを書く -/
def writeRun (code codeLen : Array Nat) (w : Writer) (r : Nat × Nat × Nat) : Writer :=
  w.put code[r.1]! codeLen[r.1]! |>.put r.2.1 r.2.2

/-- 動的ハフマンの表を書く -/
def writeTables (w : Writer) (p : Plan) : Writer :=
  let w := w.put (p.litLen.size - 257) 5 |>.put (p.distLen.size - 1) 5 |>.put (p.ncode - 4) 4
  let w := (List.range' 0 p.ncode).foldl (fun w i => w.put p.codeLen[codeOrder[i]!]! 3) w
  p.runs.foldl (writeRun (canonical p.codeLen) p.codeLen) w

/-- 位置 `p` から `n` バイトを、そのまま書く -/
def writeBytes (data : ByteArray) : (p n : Nat) → Writer → Writer
  | _, 0, w => w
  | p, n + 1, w => writeBytes data (p + 1) n (w.put data[p]!.toNat 8)

/-- `data` の `p..to_` を無圧縮ブロックで書く。65535 バイトを超える分は分ける -/
def writeStored (data : ByteArray) (last p to_ : Nat) (w : Writer) : Writer :=
  let n := min 65535 (to_ - p)
  let w := w.put (if p + n = to_ then last else 0) 1 |>.put 0 2
  let w := w.align.put n 16 |>.put (65535 - n) 16
  let w := writeBytes data p n w
  if p + n < to_ then writeStored data last (p + n) to_ w else w
termination_by to_ - p

/-- 長さと距離の追加ビットの合計 -/
def extraCost (tokens : Array Token) : Nat := tokens.foldl (fun n t =>
  if t.back = 0 then n
  else n + lenExtra[codeFor lenBase t.len]! + distExtra[codeFor distBase t.back]!) 0

/-- ブロックの中身（トークンと終端記号）を書くのに必要なビット数 -/
def bodyCost (litLen distLen : Array Nat) (tokens : Array Token) : Nat := tokens.foldl (fun n t =>
  if t.back = 0 then n + litLen[t.len]!
  else n + litLen[257 + codeFor lenBase t.len]! + distLen[codeFor distBase t.back]!)
  (extraCost tokens + litLen[256]!)

/-- 動的ハフマンの表を書くのに必要なビット数 -/
def headerCost (p : Plan) : Nat :=
  p.runs.foldl (fun n r => n + p.codeLen[r.1]! + r.2.2) (14 + 3 * p.ncode)

/-- `tokens`（元データの `from_..to_`）を、無圧縮・固定・動的のうち短い形で書く -/
def writeBlock (w : Writer) (data : ByteArray) (tokens : Array Token)
    (from_ to_ : Nat) (last : Nat) : Writer :=
  let plan := makePlan tokens
  let dynamic := headerCost plan + bodyCost plan.litLen plan.distLen tokens
  let fixed := bodyCost fixedLitLengths fixedDistLengths tokens
  let bytes := to_ - from_
  let stored := (bytes + 5 * (bytes / 65535 + 1)) * 8
  if stored < min dynamic fixed then
    writeStored data last from_ to_ w
  else if dynamic < fixed && (planOk plan tokens && rfcPlan plan) then
    writeBody (writeTables (w.put last 1 |>.put 2 2) plan) plan.litLen plan.distLen tokens
  else if stored < fixed then
    -- 表が検査に通らなかったとき。固定より無圧縮が短ければ、そちらにする
    writeStored data last from_ to_ w
  else
    writeBody (w.put last 1 |>.put 1 2) fixedLitLengths fixedDistLengths tokens

/-- 1 ブロックに入れるトークン数 -/
def blockTokens : Nat := 16384

/-- トークンが表すバイト数 -/
def tokenSize (t : Token) : Nat := if t.back = 0 then 1 else t.len

def deflateBlocks (data : ByteArray) (tokens : Array Token) (start from_ : Nat) (w : Writer) : Writer :=
  let chunk := tokens.extract start (start + blockTokens)
  let to_ := chunk.foldl (fun n t => n + tokenSize t) from_
  if tokens.size ≤ start + blockTokens then
    writeBlock w data chunk from_ to_ 1
  else
    deflateBlocks data tokens (start + blockTokens) to_ (writeBlock w data chunk from_ to_ 0)
termination_by tokens.size - start
decreasing_by
  simp only [blockTokens] at *
  omega

/-- zlib 形式（RFC 1950）で圧縮する -/
def compress (data : ByteArray) : ByteArray :=
  let w := (deflateBlocks data (tokenize data) 0 0
    { out := ByteArray.empty.push 0x78 |>.push 0x9c }).align
  pushBe32 w.out (adler32 data)

/-! ### 固定ハフマンだけで圧縮する -/

/-- 全体を 1 つの固定ハフマンのブロックにする -/
def deflateFixed (w : Writer) (data : ByteArray) : Writer :=
  (writeBody (w.put 1 1 |>.put 1 2) fixedLitLengths fixedDistLengths (tokenize data)).align

/-- zlib 形式で、固定ハフマンだけを使って圧縮する -/
def compressFixed (data : ByteArray) : ByteArray :=
  let w := deflateFixed { out := ByteArray.empty.push 0x78 |>.push 0x9c } data
  pushBe32 w.out (adler32 data)

end Hlang.Zlib
