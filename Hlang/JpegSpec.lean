/-!
JPEG（ベースラインとプログレッシブ、ハフマン符号）の画像データの仕様（規則で書いた関係）。実装（`Hlang.Jpeg`）は読み込まない。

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

/-! ## プログレッシブ（付属書 G）

係数を何回もの走査に分けて送る。`al` は、その走査で送らずに残す下のビットの数。`eob` は、
範囲の残りが全部 0 のブロックが、このブロックの後にいくつ続くか。 -/

/-- 1 回目の AC の走査での、1 ブロックの範囲。最後は、後に続くブロックの数 -/
inductive AcFirst (t : Table) (al : Nat) : List Bool → List Int → (eob : Nat) → Prop
  | done : AcFirst t al [] [] 0
  /-- このブロックの残りと、続く `2 ^ run + n - 1` 個のブロックは全部 0 -/
  | eob {run n bits m} : run < 15 → t.Code bits (16 * run) → n < 2 ^ run → 1 ≤ m →
      AcFirst t al (bits ++ bitsOf n run) (List.replicate m 0) (2 ^ run + n - 1)
  | zeros {bits more rest e} : t.Code bits 0xf0 → AcFirst t al more rest e →
      AcFirst t al (bits ++ more) (List.replicate 16 0 ++ rest) e
  | coef {run s v bits value more rest e} : run < 16 → 1 ≤ s → s < 16 → t.Code bits (16 * run + s) →
      Value s value v → AcFirst t al more rest e →
      AcFirst t al (bits ++ value ++ more) (List.replicate run 0 ++ v * 2 ^ al :: rest) e

/-- もう 0 でない係数に 1 ビットずつ足す。1 なら絶対値が `2 ^ al` 増える。0 の係数は `zeros` 個あり、
ビットを使わない -/
inductive Correct (al : Nat) : List Bool → (zeros : Nat) → (old new : List Int) → Prop
  | nil : Correct al [] 0 [] []
  | zero {bits z old new} : Correct al bits z old new → Correct al bits (z + 1) (0 :: old) (0 :: new)
  | keep {bits z c old new} : c ≠ 0 → Correct al bits z old new →
      Correct al (false :: bits) z (c :: old) (c :: new)
  | up {bits z c old new} : 0 < c → Correct al bits z old new →
      Correct al (true :: bits) z (c :: old) ((c + 2 ^ al) :: new)
  | down {bits z c old new} : c < 0 → Correct al bits z old new →
      Correct al (true :: bits) z (c :: old) ((c - 2 ^ al) :: new)

/-- 2 回目からの AC の走査での、1 ブロックの範囲。`old` が前の値、`new` が後の値 -/
inductive AcRefine (t : Table) (al : Nat) : List Bool → (old new : List Int) → (eob : Nat) → Prop
  | done : AcRefine t al [] [] [] 0
  /-- このブロックの残りと、続く `2 ^ run + n - 1` 個のブロックには、新しい係数がない -/
  | eob {run n z bits fix old new} : run < 15 → t.Code bits (16 * run) → n < 2 ^ run → old ≠ [] →
      Correct al fix z old new → AcRefine t al (bits ++ bitsOf n run ++ fix) old new (2 ^ run + n - 1)
  /-- 0 を `run` 個飛ばした次の 0 を、新しい係数にする。`s = 0` は、0 が 16 個続く印（`f0`） -/
  | coef {run s v bits value fix more old new old' new' e} : run < 16 → s = 1 ∨ (s = 0 ∧ run = 15) →
      t.Code bits (16 * run + s) → Value s value v → Correct al fix run old new →
      AcRefine t al more old' new' e →
      AcRefine t al (bits ++ value ++ fix ++ more) (old ++ 0 :: old') (new ++ v * 2 ^ al :: new') e

/-- 走査の種類。`ss` と `se` は係数の範囲（両端を含む） -/
inductive Part where
  | whole
  | dcFirst (al : Nat)
  | dcRefine (al : Nat)
  | acFirst (ss se al : Nat)
  | acRefine (ss se al : Nat)

/-- 1 回の走査が 1 つのブロックを `old` から `new` に変える。`pred` は直前の DC、`eob` は、
残りが 0 のブロックが、このブロックも入れてあといくつ続くか。プライム付きは次のブロックに渡す値 -/
inductive Step (dc ac : Table) : Part → (pred : Int) → (eob : Nat) → List Bool →
    (old new : List Int) → (pred' : Int) → (eob' : Nat) → Prop
  | whole {pred e bits old v vs} : Block dc ac pred bits (v :: vs) →
      Step dc ac .whole pred e bits old (v :: vs) v e
  | dcFirst {al pred e s d bits value c rest} : s < 16 → dc.Code bits s → Value s value d →
      Step dc ac (.dcFirst al) pred e (bits ++ value) (c :: rest) ((pred + d) * 2 ^ al :: rest) (pred + d) e
  | dcKeep {al pred e c rest} : Step dc ac (.dcRefine al) pred e [false] (c :: rest) (c :: rest) pred e
  | dcAdd {al pred e c rest} :
      Step dc ac (.dcRefine al) pred e [true] (c :: rest) ((c + 2 ^ al) :: rest) pred e
  | acSkip {ss se al pred e old} : Step dc ac (.acFirst ss se al) pred (e + 1) [] old old pred e
  | acFirst {ss se al pred bits head band new tail e} : head.length = ss → band.length = se + 1 - ss →
      se < 64 → new.length = band.length → AcFirst ac al bits new e →
      Step dc ac (.acFirst ss se al) pred 0 bits (head ++ band ++ tail) (head ++ new ++ tail) pred e
  | acCorrect {ss se al pred bits z head band new tail e} : head.length = ss → band.length = se + 1 - ss →
      Correct al bits z band new →
      Step dc ac (.acRefine ss se al) pred (e + 1) bits (head ++ band ++ tail) (head ++ new ++ tail) pred e
  | acRefine {ss se al pred bits head band new tail e} : head.length = ss → band.length = se + 1 - ss →
      se < 64 → AcRefine ac al bits band new e →
      Step dc ac (.acRefine ss se al) pred 0 bits (head ++ band ++ tail) (head ++ new ++ tail) pred e

def updateBlock (f : Nat → List Int) (i : Nat) (v : List Int) : Nat → List Int :=
  fun j => if j = i then v else f j

/-- 走査 1 区間が、画像全体のブロックを `old` から `new` に変える。並びの要素は
(ブロックの番号, 成分, DC の表, AC の表) -/
inductive Steps (part : Part) : List (Nat × Nat × Table × Table) → (pred : Nat → Int) → (eob : Nat) →
    List Bool → (old new : Nat → List Int) → Prop
  | nil {pred e old} : Steps part [] pred e [] old old
  | cons {i c dc ac order pred e bits more old new block pred' e'} :
      Step dc ac part (pred c) e bits (old i) block pred' e' →
      Steps part order (update pred c pred') e' more (updateBlock old i block) new →
      Steps part ((i, c, dc, ac) :: order) pred e (bits ++ more) old new

end Hlang.JpegSpec
