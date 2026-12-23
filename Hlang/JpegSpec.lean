/-!
JPEG（ベースライン、ハフマン符号）の画像データの仕様（規則で書いた関係）。実装（`Hlang.Jpeg`）は読み込まない。

規格は ITU-T T.81。ブロックは 64 個の係数で、ジグザグ順。
-/

namespace Hlang.JpegSpec

/-- `v` の下位 `n` ビット。上のビットが先 -/
def bitsOf (v : Nat) : (n : Nat) → List Bool
  | 0 => []
  | n + 1 => v.testBit n :: bitsOf v n

/-- 符号表: 長さ 1, 2, … の符号の数と、符号の短い順の記号 -/
structure Table where
  counts : List Nat
  vals : List UInt8

/-- 記号の符号（付属書 C）。`first` は、長さ `len` の符号を使い切った次の値。
同じ長さの符号は 1 ずつ増え、長さが 1 つ増えると 2 倍になる -/
inductive CodeFrom : (counts : List Nat) → (vals : List UInt8) → (len first : Nat) →
    List Bool → (sym : Nat) → Prop
  | here {c cs vals len first j s} : j < c → vals[j]? = some s → 2 * first + j < 2 ^ (len + 1) →
      CodeFrom (c :: cs) vals len first (bitsOf (2 * first + j) (len + 1)) s.toNat
  | later {c cs vals len first bits sym} : CodeFrom cs (vals.drop c) (len + 1) (2 * first + c) bits sym →
      CodeFrom (c :: cs) vals len first bits sym

def Table.Code (t : Table) (bits : List Bool) (sym : Nat) : Prop := CodeFrom t.counts t.vals 0 0 bits sym

/-- `s` ビットの値（付属書 F の表 F.1）。負の数は、絶対値のビットを反転したもの -/
inductive Value : (s : Nat) → List Bool → Int → Prop
  | zero : Value 0 [] 0
  | pos {s n} : 2 ^ s ≤ n → n < 2 ^ (s + 1) → Value (s + 1) (bitsOf n (s + 1)) n
  | neg {s n} : 2 ^ s ≤ n → n < 2 ^ (s + 1) →
      Value (s + 1) (bitsOf (2 ^ (s + 1) - 1 - n) (s + 1)) (-(n : Int))

/-- AC の並び -/
inductive Ac (t : Table) : List Bool → List Int → Prop
  | done : Ac t [] []
  /-- 残りは全部 0 -/
  | eob {bits n} : t.Code bits 0 → 1 ≤ n → Ac t bits (List.replicate n 0)
  /-- 0 が 16 個 -/
  | zeros {bits more rest} : t.Code bits 0xf0 → Ac t more rest →
      Ac t (bits ++ more) (List.replicate 16 0 ++ rest)
  /-- 0 が `run` 個の後に、`s` ビットの値 -/
  | coef {run s v bits value more rest} : run < 16 → 1 ≤ s → s < 16 → t.Code bits (16 * run + s) →
      Value s value v → Ac t more rest →
      Ac t (bits ++ value ++ more) (List.replicate run 0 ++ v :: rest)

/-- 1 つのブロック。DC は `pred` との差 -/
inductive Block (dc ac : Table) (pred : Int) : List Bool → List Int → Prop
  | mk {s d bits value more rest} : s < 16 → dc.Code bits s → Value s value d → Ac ac more rest →
      rest.length = 63 → Block dc ac pred (bits ++ value ++ more) ((pred + d) :: rest)

def update (f : Nat → Int) (i : Nat) (v : Int) : Nat → Int := fun j => if j = i then v else f j

/-- ブロックの並び。並びの要素は (成分, DC の表, AC の表)。`pred` は、成分ごとの直前の DC -/
inductive Scan : List (Nat × Table × Table) → (pred : Nat → Int) → List Bool → List (List Int) → Prop
  | nil {pred} : Scan [] pred [] []
  | cons {i dc ac order pred bits more v vs rest} : Block dc ac (pred i) bits (v :: vs) →
      Scan order (update pred i v) more rest →
      Scan ((i, dc, ac) :: order) pred (bits ++ more) ((v :: vs) :: rest)

end Hlang.JpegSpec
