import Hlang.PngSpec

/-!
zlib 形式（RFC 1950）と DEFLATE（RFC 1951）の仕様（規則で書いた関係）。
`others/prolog/deflate_spec.pl` の写し。実装（`Hlang.Zlib`）は読み込まない。

圧縮の仕方は限定しない。ブロックの分け方、種類、一致の選び方、ハフマン符号の長さは自由。
ビット列は送る順に並べる。展開の途中の出力は「直近が先頭」のリストで持つ。
-/

namespace Hlang.DeflateSpec

open Hlang.PngSpec (Be32)

/-! ## ビット列 -/

/-- `num(N, V, ...)`: 下位ビットから並んだ N ビットの整数 -/
inductive Num : Nat → Nat → List Bool → Prop
  | zero : Num 0 0 []
  | succ {n v bits} (b : Bool) : Num n v bits → Num (n + 1) (b.toNat + 2 * v) (b :: bits)

/-- `byte_bits` -/
inductive ByteBits : List UInt8 → List Bool → Prop
  | nil : ByteBits [] []
  | cons {byte bytes head tail} :
      Num 8 byte.toNat head → ByteBits bytes tail → ByteBits (byte :: bytes) (head ++ tail)

/-! ## 正準ハフマン符号 -/

/-- `first_code`: 長さ n の最初の符号。長さ 0 は「符号なし」なので数えない -/
def firstCode (lengths : List Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (firstCode lengths n + if n = 0 then 0 else lengths.count n) * 2

/-- `valid_lengths`: 符号が足りなくならない長さの組 -/
def ValidLengths (lengths : List Nat) : Prop :=
  (∀ l ∈ lengths, l ≤ 15) ∧
    ∀ n, 0 < n → n ≤ 15 → firstCode lengths n + lengths.count n ≤ 2 ^ n

/-- `codeword`: 記号 s の符号語。符号は上位ビットから送る -/
inductive Codeword (lengths : List Nat) (s : Nat) : List Bool → Prop
  | mk {l low} :
      lengths[s]? = some l → 0 < l → l ≤ 15 →
      Num l (firstCode lengths l + (lengths.take s).count l) low →
      Codeword lengths s low.reverse

/-! ## 長さと距離 -/

/-- `len_code`。記号 257 から順の (基準, 追加ビット数) -/
def lenCodes : List (Nat × Nat) :=
  [(3,0), (4,0), (5,0), (6,0), (7,0), (8,0), (9,0), (10,0), (11,1), (13,1), (15,1), (17,1),
   (19,2), (23,2), (27,2), (31,2), (35,3), (43,3), (51,3), (59,3), (67,4), (83,4), (99,4),
   (115,4), (131,5), (163,5), (195,5), (227,5), (258,0)]

/-- `dist_code`。記号 0 から順の (基準, 追加ビット数) -/
def distCodes : List (Nat × Nat) :=
  [(1,0), (2,0), (3,0), (4,0), (5,1), (7,1), (9,2), (13,2), (17,3), (25,3), (33,4), (49,4),
   (65,5), (97,5), (129,6), (193,6), (257,7), (385,7), (513,8), (769,8), (1025,9), (1537,9),
   (2049,10), (3073,10), (4097,11), (6145,11), (8193,12), (12289,12), (16385,13), (24577,13)]

/-- `copy(長さ, 距離, 出力, 写した後の出力)` -/
inductive Copy : Nat → Nat → List UInt8 → List UInt8 → Prop
  | zero {back out} : Copy 0 back out out
  | succ {n back out0 out b} :
      0 < back → out0[back - 1]? = some b → Copy n back (b :: out0) out →
      Copy (n + 1) back out0 out

/-! ## ブロックの中身 -/

/-- `body(長さと文字の符号, 距離の符号, ビット列, 出力, 後の出力)` -/
inductive Body (lit dist : List Nat) : List Bool → List UInt8 → List UInt8 → Prop
  | stop {code out} : Codeword lit 256 code → Body lit dist code out out
  | literal {s code bits out0 out} :
      s < 256 → Codeword lit s code → Body lit dist bits (s.toUInt8 :: out0) out →
      Body lit dist (code ++ bits) out0 out
  | copy {s base extra code v x d distBase distExtra dcode dv y bits out0 out1 out} :
      257 ≤ s → lenCodes[s - 257]? = some (base, extra) → Codeword lit s code → Num extra v x →
      distCodes[d]? = some (distBase, distExtra) → Codeword dist d dcode → Num distExtra dv y →
      distBase + dv ≤ out0.length → Copy (base + v) (distBase + dv) out0 out1 →
      Body lit dist bits out1 out →
      Body lit dist (code ++ x ++ dcode ++ y ++ bits) out0 out

/-! ## 動的ハフマンの表 -/

def codeOrder : List Nat := [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15]

/-- `three_bits` -/
inductive ThreeBits : List Nat → List Bool → Prop
  | nil : ThreeBits [] []
  | cons {v vs head tail} : Num 3 v head → ThreeBits vs tail → ThreeBits (v :: vs) (head ++ tail)

/-- `cl_length`: 符号長の符号長は `codeOrder` の順に並び、足りない分は 0 -/
def clLengths (values : List Nat) : List Nat :=
  (List.range 19).map fun s => values[codeOrder.idxOf s]?.getD 0

/-- `run(記号, 読んだ分, 後の読んだ分, ビット列)` -/
inductive Run : Nat → List Nat → List Nat → List Bool → Prop
  | literal {s acc} : s < 16 → Run s acc (s :: acc) []
  | previous {p acc v bits} :
      Num 2 v bits → Run 16 (p :: acc) (List.replicate (v + 3) p ++ p :: acc) bits
  | zeros {acc v bits} : Num 3 v bits → Run 17 acc (List.replicate (v + 3) 0 ++ acc) bits
  | manyZeros {acc v bits} : Num 7 v bits → Run 18 acc (List.replicate (v + 11) 0 ++ acc) bits

/-- `lengths(符号, 個数, 読んだ分（直近が先頭）, 結果, ビット列)` -/
inductive Lengths (cl : List Nat) (total : Nat) : List Nat → List Nat → List Bool → Prop
  | done {acc} : acc.length = total → Lengths cl total acc acc.reverse []
  | step {s acc acc1 res code x bits} :
      acc.length < total → Codeword cl s code → Run s acc acc1 x →
      Lengths cl total acc1 res bits → Lengths cl total acc res (code ++ x ++ bits)

/-- `tables(文字と長さの符号長, 距離の符号長, ビット列)` -/
inductive Tables (lit dist : List Nat) : List Bool → Prop
  | mk {hlit hdist hclen a b c values d e} :
      Num 5 hlit a → Num 5 hdist b → Num 4 hclen c →
      values.length = hclen + 4 → ThreeBits values d →
      ValidLengths (clLengths values) →
      Lengths (clLengths values) (hlit + 257 + hdist + 1) [] (lit ++ dist) e →
      lit.length = hlit + 257 →
      Tables lit dist (a ++ b ++ c ++ d ++ e)

/-! ## ブロック -/

def fixedLit : List Nat :=
  List.replicate 144 8 ++ List.replicate 112 9 ++ List.replicate 24 7 ++ List.replicate 8 8

def fixedDist : List Nat := List.replicate 30 5

/-- `block(種類, 見出しの直後の位置, ビット列, 出力, 後の出力)` -/
inductive Block : Nat → Nat → List Bool → List UInt8 → List UInt8 → Prop
  | stored {pos pad len nlen l n data d out} :
      pad.length < 8 → (pos + pad.length) % 8 = 0 → Num 16 len l → Num 16 nlen n →
      len + nlen = 65535 → data.length = len → ByteBits data d →
      Block 0 pos (pad ++ l ++ n ++ d) out (data.reverse ++ out)
  | fixed {pos bits out0 out} :
      ValidLengths fixedLit → ValidLengths fixedDist → Body fixedLit fixedDist bits out0 out →
      Block 1 pos bits out0 out
  | dynamic {pos lit dist t bits out0 out} :
      Tables lit dist t → ValidLengths lit → ValidLengths dist → Body lit dist bits out0 out →
      Block 2 pos (t ++ bits) out0 out

/-- `blocks(先頭の位置, ビット列, 出力, 後の出力)` -/
inductive Blocks : Nat → List Bool → List UInt8 → List UInt8 → Prop
  | final {pos f t type b out0 out} :
      Num 1 1 f → Num 2 type t → Block type (pos + 3) b out0 out →
      Blocks pos (f ++ t ++ b) out0 out
  | more {pos f t type b rest out0 out1 out} :
      Num 1 0 f → Num 2 type t → Block type (pos + 3) b out0 out1 →
      Blocks (pos + (f ++ t ++ b).length) rest out1 out →
      Blocks pos (f ++ t ++ b ++ rest) out0 out

/-! ## zlib の枠 -/

/-- `adler(バイト列, S1, S2, 値)` -/
inductive Adler : List UInt8 → Nat → Nat → Nat → Prop
  | nil {s1 s2} : Adler [] s1 s2 (s2 * 2 ^ 16 + s1)
  | cons {b bs s1 s2 sum} :
      Adler bs ((s1 + b.toNat) % 65521) ((s2 + (s1 + b.toNat) % 65521) % 65521) sum →
      Adler (b :: bs) s1 s2 sum

/-- `zlib(生データ, 圧縮データ)` -/
inductive Zlib (raw : List UInt8) : List UInt8 → Prop
  | mk {cmf flg data bits padding out sum tail} :
      cmf.toNat % 16 = 8 → (cmf.toNat * 256 + flg.toNat) % 31 = 0 → flg.toNat &&& 32 = 0 →
      ByteBits data (bits ++ padding) → padding.length < 8 →
      Blocks 0 bits [] out → raw = out.reverse →
      Adler raw 1 0 sum → Be32 sum tail →
      Zlib raw (cmf :: flg :: (data ++ tail))

end Hlang.DeflateSpec
