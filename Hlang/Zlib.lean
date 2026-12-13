/-!
zlib 形式（RFC 1950）と DEFLATE（RFC 1951）の圧縮と展開。外部ライブラリなし。

* `compress`: LZ77（ハッシュチェーン）。ブロックごとに無圧縮・固定・動的ハフマンから短いものを選ぶ
* `decompress`: 3 種類のブロックすべてを展開し、Adler-32 を確かめる
-/

namespace Hlang.Zlib

/-! ## 共通 -/

def adler32 (b : ByteArray) : UInt32 := Id.run do
  let mut s1 : UInt32 := 1
  let mut s2 : UInt32 := 0
  for x in b do
    s1 := (s1 + x.toUInt32) % 65521
    s2 := (s2 + s1) % 65521
  return (s2 <<< 16) ||| s1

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
private def codeOrder : Array Nat := #[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15]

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

def dynamicTables : M (Huff × Huff) := do
  let nlit := (← bits 5) + 257
  let ndist := (← bits 5) + 1
  let ncode := (← bits 4) + 4
  let mut codeLengths := Array.replicate 19 0
  for i in [0:ncode] do
    codeLengths := codeLengths.set! codeOrder[i]! (← bits 3)
  let codeHuff := Huff.build codeLengths
  let mut lengths : Array Nat := #[]
  while lengths.size < nlit + ndist do
    let s ← codeHuff.decode
    if s < 16 then
      lengths := lengths.push s
    else
      if s == 16 && lengths.isEmpty then throw "符号長の繰り返しが不正"
      let value := if s == 16 then lengths.back! else 0
      let times ← if s == 16 then pure ((← bits 2) + 3)
                  else if s == 17 then pure ((← bits 3) + 3)
                  else pure ((← bits 7) + 11)
      for _ in [0:times] do
        lengths := lengths.push value
  if lengths.size != nlit + ndist then throw "符号長の個数が合わない"
  return (Huff.build (lengths.extract 0 nlit), Huff.build (lengths.extract nlit lengths.size))

/-- 無圧縮ブロックを展開する -/
def inflateStored (limit : Nat) (out : ByteArray) : M ByteArray := do
  modify fun s => { s with pos := (s.pos + 7) / 8 * 8 }
  let len ← bits 16
  let nlen ← bits 16
  if len + nlen != 0xffff then throw "無圧縮ブロックの長さが不正"
  if out.size + len > limit then throw "展開後のデータが大きすぎる"
  let mut out := out
  for _ in [0:len] do
    out := out.push (← bits 8).toUInt8
  return out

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

private def writeTokens (w : Writer) (tokens : Array Token) (start stop : Nat)
    (litLen distLen : Array Nat) : Writer := Id.run do
  let lit := canonical litLen
  let dist := canonical distLen
  let mut w := w
  for k in [start:stop] do
    w := writeToken lit litLen dist distLen w tokens[k]!
  return w.put lit[256]! litLen[256]!

/-- 符号長の並びを 0〜18 の記号にする。(記号, 追加ビットの値, 追加ビット数) -/
private def runLengths (lengths : Array Nat) : Array (Nat × Nat × Nat) := Id.run do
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

/-- トークン `start..stop`（元データの `from_..to_`）を、無圧縮・固定・動的のうち短い形で書く -/
private def writeBlock (w : Writer) (data : ByteArray) (tokens : Array Token)
    (start stop from_ to_ : Nat) (final : Bool) : Writer := Id.run do
  let mut litFreq := Array.replicate 286 0
  let mut distFreq := Array.replicate 30 0
  let mut extra := 0
  for k in [start:stop] do
    let t := tokens[k]!
    if t.back == 0 then
      litFreq := litFreq.modify t.len (· + 1)
    else
      let i := codeFor lenBase t.len
      let d := codeFor distBase t.back
      litFreq := litFreq.modify (257 + i) (· + 1)
      distFreq := distFreq.modify d (· + 1)
      extra := extra + lenExtra[i]! + distExtra[d]!
  litFreq := litFreq.modify 256 (· + 1)
  let cost (freq lengths : Array Nat) : Nat := Id.run do
    let mut sum := 0
    for h : i in [0:freq.size] do
      sum := sum + freq[i] * lengths[i]!
    return sum
  -- 動的ハフマンのヘッダ
  let litLen := codeLengths litFreq 15
  let distLen := codeLengths distFreq 15
  let mut nlit := 286
  while nlit > 257 && litLen[nlit - 1]! == 0 do nlit := nlit - 1
  let mut ndist := 30
  while ndist > 1 && distLen[ndist - 1]! == 0 do ndist := ndist - 1
  let runs := runLengths (litLen.extract 0 nlit ++ distLen.extract 0 ndist)
  let codeFreq := runs.foldl (fun f r => f.modify r.1 (· + 1)) (Array.replicate 19 0)
  let codeLen := codeLengths codeFreq 7
  let mut ncode := 19
  while ncode > 4 && codeLen[codeOrder[ncode - 1]!]! == 0 do ncode := ncode - 1
  let header := runs.foldl (fun n r => n + codeLen[r.1]! + r.2.2) (14 + 3 * ncode)
  let dynamic := header + cost litFreq litLen + cost distFreq distLen + extra
  let fixed := cost litFreq fixedLitLengths + cost distFreq fixedDistLengths + extra
  let bytes := to_ - from_
  let stored := (bytes + 5 * (bytes / 65535 + 1)) * 8
  let last := if final then 1 else 0
  let mut w := w
  if stored < min dynamic fixed then
    let mut p := from_
    repeat
      let n := min 65535 (to_ - p)
      w := w.put (if p + n == to_ then last else 0) 1 |>.put 0 2
      w := w.align |>.put n 16 |>.put (65535 - n) 16
      for i in [p:p + n] do
        w := w.put data[i]!.toNat 8
      p := p + n
    until p == to_
    return w
  if fixed ≤ dynamic then
    w := w.put last 1 |>.put 1 2
    return writeTokens w tokens start stop fixedLitLengths fixedDistLengths
  w := w.put last 1 |>.put 2 2
  w := w.put (nlit - 257) 5 |>.put (ndist - 1) 5 |>.put (ncode - 4) 4
  for i in [0:ncode] do
    w := w.put codeLen[codeOrder[i]!]! 3
  let code := canonical codeLen
  for (s, value, n) in runs do
    w := w.put code[s]! codeLen[s]! |>.put value n
  return writeTokens w tokens start stop litLen distLen

/-- 1 ブロックに入れるトークン数 -/
private def blockTokens : Nat := 16384

private def deflate (w : Writer) (data : ByteArray) : Writer := Id.run do
  let tokens := tokenize data
  let mut w := w
  let mut start := 0
  let mut from_ := 0
  repeat
    let stop := min tokens.size (start + blockTokens)
    let mut to_ := from_
    for k in [start:stop] do
      let t := tokens[k]!
      to_ := to_ + (if t.back == 0 then 1 else t.len)
    w := writeBlock w data tokens start stop from_ to_ (stop == tokens.size)
    start := stop
    from_ := to_
  until start == tokens.size
  return w.align

/-- zlib 形式（RFC 1950）で圧縮する -/
def compress (data : ByteArray) : ByteArray :=
  let w := deflate { out := ByteArray.empty.push 0x78 |>.push 0x9c } data
  pushBe32 w.out (adler32 data)

/-! ### 固定ハフマンだけで圧縮する -/

/-- 全体を 1 つの固定ハフマンのブロックにする -/
def deflateFixed (w : Writer) (data : ByteArray) : Writer :=
  let lit := canonical fixedLitLengths
  let dist := canonical fixedDistLengths
  let w := w.put 1 1 |>.put 1 2
  let w := (tokenize data).toList.foldl (writeToken lit fixedLitLengths dist fixedDistLengths) w
  (w.put lit[256]! fixedLitLengths[256]!).align

/-- zlib 形式で、固定ハフマンだけを使って圧縮する -/
def compressFixed (data : ByteArray) : ByteArray :=
  let w := deflateFixed { out := ByteArray.empty.push 0x78 |>.push 0x9c } data
  pushBe32 w.out (adler32 data)

end Hlang.Zlib
