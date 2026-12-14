import Hlang.DeflateSpecProofs
import Hlang.PngStep

/-!
固定ハフマンでの、最短になる LZ77 の区切り方。

区切り方を「位置 0 から終わりまでの道」と見る。1 バイトをそのまま書く道と、「長さと距離」で
参照する道があり、どれもビット数が決まっている。後ろの位置から順に最小値を求める（動的計画法）。

主な定理

* `optimal_correct`: `optimalBits` は、仕様どおりの固定ハフマンのブロックで、もとのデータを表す
* `optimal_minimal`: 固定ハフマンのブロックだけでそのデータを表すビット列は、どれもそれ以上長い

下界の定理は、仕様 (`DeflateSpec`) のビット列について述べる。下で定義するビット数の式は、
証明の途中で使うだけである。
-/

namespace Hlang.Optimal

open Hlang.DeflateSpec
open Hlang.Zlib (natBits num_spec)
open Hlang.PngStep (Token)

/-! ## 記号とビット数 -/

/-- 長さ `len` を表す符号の番号。基準が `len` 以下の最後のもの -/
def lenIdx (len : Nat) : Nat := lenCodes.countP (·.1 ≤ len) - 1

def distIdx (dist : Nat) : Nat := distCodes.countP (·.1 ≤ dist) - 1

def lenEntry (k : Nat) : Nat × Nat := lenCodes[k]?.getD (0, 0)

def distEntry (k : Nat) : Nat × Nat := distCodes[k]?.getD (0, 0)

def litLen (s : Nat) : Nat := fixedLit[s]?.getD 0

def litCost (b : UInt8) : Nat := litLen b.toNat

def lenCost (len : Nat) : Nat := litLen (257 + lenIdx len) + (lenEntry (lenIdx len)).2

def distCost (dist : Nat) : Nat := 5 + (distEntry (distIdx dist)).2

/-! ## 一致を探す -/

/-- `i` から `k` バイトまで一致している。あと `fuel` バイトまで調べる -/
def mlen (d : Array UInt8) (i dist : Nat) : (fuel k : Nat) → Nat
  | 0, k => k
  | f + 1, k => if d[i + k]? = d[i + k - dist]? then mlen d i dist f (k + 1) else k

/-- 調べる長さの上限 -/
def limit (d : Array UInt8) (i : Nat) : Nat := min 258 (d.size - i)

def matchLen (d : Array UInt8) (i dist : Nat) : Nat := mlen d i dist (limit d i) 0

/-- `i` から `len` バイトが、`dist` バイト前からの並びと同じ -/
def Same (d : Array UInt8) (i dist len : Nat) : Prop := ∀ j < len, d[i + j]? = d[i + j - dist]?

/-- 位置 `i` で使える参照 -/
structure Valid (d : Array UInt8) (i len dist : Nat) : Prop where
  three : 3 ≤ len
  lim : len ≤ limit d i
  pos : 1 ≤ dist
  near : dist ≤ 32768
  back : dist ≤ i
  same : Same d i dist len

/-- 距離 1 から `k` まで調べた結果。(どの長さまで候補があるか, (長さ, 距離) の候補) -/
def cands (d : Array UInt8) (i : Nat) : Nat → Nat × List (Nat × Nat)
  | 0 => (2, [])
  | k + 1 =>
    let prev := cands d i k
    if prev.1 < limit d i then
      let m := matchLen d i (k + 1)
      (max prev.1 m, (List.range' (prev.1 + 1) (m - prev.1)).map (·, k + 1) ++ prev.2)
    else prev

/-! ## 最小値の表 -/

abbrev Entry := Nat × Token

/-- 表の先頭から `l` 個先の位置の最小値 -/
def costAt (rest : List Entry) (l : Nat) : Nat := (rest[l - 1]?.getD (0, .lit 0)).1

def better (rest : List Entry) (best : Entry) (c : Nat × Nat) : Entry :=
  let cost := lenCost c.1 + distCost c.2 + costAt rest c.1
  if cost < best.1 then (cost, .copy c.1 c.2) else best

def step (d : Array UInt8) (i : Nat) (rest : List Entry) : Entry :=
  let b := d[i]?.getD 0
  (cands d i (min i 32768)).2.foldl (better rest) (litCost b + costAt rest 1, .lit b)

/-- 後ろ `k` 位置ぶんの表。先頭が位置 `size - k` -/
def table (d : Array UInt8) : Nat → List Entry
  | 0 => [(0, .lit 0)]
  | k + 1 =>
    let rest := table d k
    step d (d.size - (k + 1)) rest :: rest

def entry (d : Array UInt8) (i : Nat) : Entry := (table d (d.size - i)).head?.getD (0, .lit 0)

/-- 位置 `i` から終わりまでの最小のビット数 -/
def opt (d : Array UInt8) (i : Nat) : Nat := (entry d i).1

def width : Token → Nat
  | .lit _ => 1
  | .copy len _ => len

/-- 表を一度だけ作り、前から道をたどる -/
def walk (tbl : Array Entry) : (fuel i : Nat) → List Token
  | 0, _ => []
  | f + 1, i =>
    if i + 1 < tbl.size then
      let t := (tbl[i]?.getD (0, .lit 0)).2
      t :: walk tbl f (i + width t)
    else []

def parse (d : Array UInt8) : List Token := walk (table d d.size).toArray d.size 0

/-! ## ビット列 -/

def code (lengths : List Nat) (s : Nat) : List Bool :=
  let l := lengths[s]?.getD 0
  (natBits (firstCode lengths l + (lengths.take s).count l) l).reverse

def tokenBits : Token → List Bool
  | .lit b => code fixedLit b.toNat
  | .copy len dist =>
    code fixedLit (257 + lenIdx len) ++
      natBits (len - (lenEntry (lenIdx len)).1) (lenEntry (lenIdx len)).2 ++
      code fixedDist (distIdx dist) ++
      natBits (dist - (distEntry (distIdx dist)).1) (distEntry (distIdx dist)).2

/-- 最後のブロックで、固定ハフマン（BFINAL = 1, BTYPE = 01） -/
def optimalBits (d : Array UInt8) : List Bool :=
  natBits 1 1 ++ natBits 1 2 ++ ((parse d).flatMap tokenBits ++ code fixedLit 256)

/-- 固定ハフマンのブロックだけでできた列。`DeflateSpec.Blocks` の一部 -/
inductive FixedBlocks : List Bool → List UInt8 → List UInt8 → Prop
  | final {f t b out0 out} :
      Num 1 1 f → Num 2 1 t → Body fixedLit fixedDist b out0 out → FixedBlocks (f ++ t ++ b) out0 out
  | more {f t b rest out0 out1 out} :
      Num 1 0 f → Num 2 1 t → Body fixedLit fixedDist b out0 out1 → FixedBlocks rest out1 out →
      FixedBlocks (f ++ t ++ b ++ rest) out0 out

/-! ## 有限個の場合を確かめる -/

theorem len_read : ∀ k < 29, ∀ v < 32, v < 2 ^ (lenEntry k).2 →
    3 ≤ (lenEntry k).1 + v ∧ (lenEntry k).1 + v ≤ 258 ∧
      lenCost ((lenEntry k).1 + v) ≤ litLen (257 + k) + (lenEntry k).2 := by native_decide

theorem len_extra_le : ∀ k < 29, (lenEntry k).2 ≤ 5 := by decide

theorem dist_read : ∀ k < 30, ∀ v < 2 ^ (distEntry k).2,
    1 ≤ (distEntry k).1 + v ∧ (distEntry k).1 + v ≤ 32768 ∧
      distCost ((distEntry k).1 + v) ≤ 5 + (distEntry k).2 := by native_decide

theorem dist_index : ∀ k < 30, ∀ v < 2 ^ (distEntry k).2,
    distIdx ((distEntry k).1 + v) = k := by native_decide

theorem len_write : ∀ len < 259, 3 ≤ len →
    lenIdx len < 29 ∧ (lenEntry (lenIdx len)).1 ≤ len ∧
      len - (lenEntry (lenIdx len)).1 < 2 ^ (lenEntry (lenIdx len)).2 := by native_decide

theorem dist_write : ∀ dist < 32769, 1 ≤ dist →
    distIdx dist < 30 ∧ (distEntry (distIdx dist)).1 ≤ dist ∧
      dist - (distEntry (distIdx dist)).1 < 2 ^ (distEntry (distIdx dist)).2 := by native_decide

theorem extra_mono : ∀ b < 31, ∀ a ≤ b, (distEntry (a - 1)).2 ≤ (distEntry (b - 1)).2 := by decide

theorem lit_code_ok : ∀ s < 286, 0 < litLen s ∧ litLen s ≤ 15 ∧
    firstCode fixedLit (litLen s) + (fixedLit.take s).count (litLen s) < 2 ^ litLen s := by
  native_decide

theorem dist_code_ok : ∀ s < 30, fixedDist[s]? = some 5 ∧
    firstCode fixedDist 5 + (fixedDist.take s).count 5 < 2 ^ 5 := by native_decide

theorem lit_some : ∀ s < 286, fixedLit[s]? = some (litLen s) := by native_decide

theorem len_some : ∀ k < 29, lenCodes[k]? = some (lenEntry k) := by decide

theorem dist_some : ∀ k < 30, distCodes[k]? = some (distEntry k) := by decide

theorem distCost_mono {a b : Nat} (h : a ≤ b) : distCost a ≤ distCost b := by
  have hc : distCodes.countP (·.1 ≤ a) ≤ distCodes.countP (·.1 ≤ b) := by
    refine List.countP_mono_left fun x _ hx => ?_
    simp only [decide_eq_true_eq] at hx ⊢
    omega
  have hb : distCodes.countP (·.1 ≤ b) ≤ 30 := List.countP_le_length
  have := extra_mono _ (Nat.lt_succ_of_le hb) _ hc
  unfold distCost distIdx
  omega

/-! ## 一致の性質 -/

theorem mlen_sound (d : Array UInt8) (i dist f k : Nat) (h : Same d i dist k) :
    mlen d i dist f k ≤ k + f ∧ Same d i dist (mlen d i dist f k) := by
  induction f generalizing k with
  | zero => exact ⟨by simp [mlen], h⟩
  | succ f ih =>
    rw [mlen]
    split
    · next e =>
      have h' : Same d i dist (k + 1) := fun j hj => by
        by_cases hjk : j < k
        · exact h j hjk
        · have : j = k := by omega
          subst this; exact e
      obtain ⟨h1, h2⟩ := ih (k + 1) h'
      exact ⟨by omega, h2⟩
    · exact ⟨by omega, h⟩

theorem mlen_ge (d : Array UInt8) (i dist f k l : Nat) (hl : l ≤ k + f) (hk : k ≤ l)
    (h : Same d i dist l) : l ≤ mlen d i dist f k := by
  induction f generalizing k with
  | zero => simp [mlen]; omega
  | succ f ih =>
    rw [mlen]
    split
    · next e =>
      by_cases hkl : k = l
      · have mono : ∀ f k, k ≤ mlen d i dist f k := by
          intro f
          induction f with
          | zero => intro k; simp [mlen]
          | succ f ih' =>
            intro k; rw [mlen]; split
            · exact Nat.le_trans (Nat.le_succ k) (ih' (k + 1))
            · exact Nat.le_refl k
        have := mono f (k + 1)
        omega
      · exact ih (k + 1) (by omega) (by omega)
    · next e =>
      by_cases hkl : k = l
      · omega
      · exact absurd (h k (by omega)) e

/-- 候補は正しく、距離が `k` 以下の参照には、同じ長さで距離がそれ以下の候補がある -/
theorem cands_spec (d : Array UInt8) (i k : Nat) (hk : k ≤ min i 32768) :
    (∀ c ∈ (cands d i k).2, Valid d i c.1 c.2 ∧ c.2 ≤ k) ∧
    (∀ len, 3 ≤ len → len ≤ (cands d i k).1 → ∃ dist ≤ k, (len, dist) ∈ (cands d i k).2) ∧
    (∀ len dist, Valid d i len dist → dist ≤ k → ∃ dist' ≤ dist, (len, dist') ∈ (cands d i k).2) ∧
    2 ≤ (cands d i k).1 := by
  induction k with
  | zero =>
    refine ⟨by simp [cands], fun len h3 hl => ?_, fun len dist hv hd => ?_, by simp [cands]⟩
    · simp [cands] at hl; omega
    · have := hv.pos; omega
  | succ k ih =>
    obtain ⟨sound, cover, full, two⟩ := ih (by omega)
    rw [cands]
    split
    · next hlt =>
      have m := mlen_sound d i (k + 1) (limit d i) 0 (fun j hj => by omega)
      rw [Nat.zero_add] at m
      change matchLen d i (k + 1) ≤ limit d i ∧ Same d i (k + 1) (matchLen d i (k + 1)) at m
      have new : ∀ len, (cands d i k).1 < len → len ≤ matchLen d i (k + 1) →
          (len, k + 1) ∈ (List.range' ((cands d i k).1 + 1)
            (matchLen d i (k + 1) - (cands d i k).1)).map (·, k + 1) := by
        intro len h1 h2
        refine List.mem_map.mpr ⟨len, ?_, rfl⟩
        rw [List.mem_range'_1]; omega
      refine ⟨fun c hc => ?_, fun len h3 hl => ?_, fun len dist hv hd => ?_, ?_⟩
      · rcases List.mem_append.mp hc with hc | hc
        · obtain ⟨len, hlen, rfl⟩ := List.mem_map.mp hc
          rw [List.mem_range'_1] at hlen
          refine ⟨⟨by omega, by omega, by omega, by omega, by omega, ?_⟩, Nat.le_refl _⟩
          exact fun j hj => m.2 j (by omega)
        · obtain ⟨v, hd⟩ := sound c hc
          exact ⟨v, by omega⟩
      · by_cases h : len ≤ (cands d i k).1
        · obtain ⟨dist, hd, hm⟩ := cover len h3 h
          exact ⟨dist, by omega, List.mem_append_right _ hm⟩
        · exact ⟨k + 1, Nat.le_refl _,
            List.mem_append_left _ (new len (by omega) (by dsimp only at hl; omega))⟩
      · by_cases hdk : dist ≤ k
        · obtain ⟨d', hd', hm⟩ := full len dist hv hdk
          exact ⟨d', hd', List.mem_append_right _ hm⟩
        · have e : dist = k + 1 := by omega
          subst e
          by_cases h : len ≤ (cands d i k).1
          · obtain ⟨d', hd', hm⟩ := cover len hv.three h
            exact ⟨d', by omega, List.mem_append_right _ hm⟩
          · have : len ≤ matchLen d i (k + 1) :=
              mlen_ge d i (k + 1) (limit d i) 0 len (by have := hv.lim; omega) (by omega) hv.same
            exact ⟨k + 1, Nat.le_refl _, List.mem_append_left _ (new len (by omega) this)⟩
      · exact Nat.le_trans two (Nat.le_max_left ..)
    · next hge =>
      refine ⟨fun c hc => ?_, fun len h3 hl => ?_, fun len dist hv hd => ?_, two⟩
      · obtain ⟨v, hd⟩ := sound c hc
        exact ⟨v, by omega⟩
      · obtain ⟨dist, hd, hm⟩ := cover len h3 hl
        exact ⟨dist, by omega, hm⟩
      · by_cases hdk : dist ≤ k
        · exact full len dist hv hdk
        · obtain ⟨d', hd', hm⟩ := cover len hv.three (by have := hv.lim; omega)
          exact ⟨d', by omega, hm⟩

/-! ## 表の性質 -/

theorem table_get (d : Array UInt8) (k j : Nat) (h : j ≤ k) :
    (table d k)[j]? = (table d (k - j)).head? := by
  induction k generalizing j with
  | zero =>
    have : j = 0 := by omega
    subst this; rfl
  | succ k ih =>
    cases j with
    | zero => simp [table]
    | succ j =>
      rw [table]
      simp only [List.getElem?_cons_succ]
      rw [ih j (by omega), Nat.add_sub_add_right]

theorem costAt_table (d : Array UInt8) (k i l : Nat) (hk : k = d.size - (i + 1)) (h1 : 1 ≤ l)
    (hl : i + l ≤ d.size) : costAt (table d k) l = opt d (i + l) := by
  unfold costAt opt entry
  rw [table_get d k (l - 1) (by omega)]
  have : k - (l - 1) = d.size - (i + l) := by omega
  rw [this]

theorem entry_lt (d : Array UInt8) (i : Nat) (h : i < d.size) :
    entry d i = step d i (table d (d.size - (i + 1))) := by
  unfold entry
  have e : d.size - i = (d.size - (i + 1)) + 1 := by omega
  rw [e, table]
  have e' : d.size - (d.size - (i + 1) + 1) = i := by omega
  simp [e']

theorem opt_end (d : Array UInt8) : opt d d.size = 0 := by
  simp [opt, entry, table]

theorem fold_better (rest : List Entry) (cs : List (Nat × Nat)) (init : Entry) :
    let r := cs.foldl (better rest) init
    r.1 ≤ init.1 ∧ (∀ c ∈ cs, r.1 ≤ lenCost c.1 + distCost c.2 + costAt rest c.1) ∧
      (r = init ∨ ∃ c ∈ cs, r = (lenCost c.1 + distCost c.2 + costAt rest c.1, .copy c.1 c.2)) := by
  induction cs generalizing init with
  | nil => simp
  | cons c cs ih =>
    obtain ⟨h1, h2, h3⟩ := ih (better rest init c)
    have hb : (better rest init c).1 ≤ init.1 ∧
        (better rest init c).1 ≤ lenCost c.1 + distCost c.2 + costAt rest c.1 := by
      unfold better; dsimp only; split <;> refine ⟨?_, ?_⟩ <;> (try dsimp only) <;> omega
    refine ⟨Nat.le_trans h1 hb.1, fun x hx => ?_, ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact Nat.le_trans h1 hb.2
      · exact h2 x hx
    · rcases h3 with h3 | ⟨x, hx, e⟩
      · rw [List.foldl_cons, h3]
        unfold better; dsimp only; split
        · exact .inr ⟨c, by simp, rfl⟩
        · exact .inl rfl
      · exact .inr ⟨x, by simp [hx], e⟩

theorem valid_size {d : Array UInt8} {i len dist : Nat} (v : Valid d i len dist) :
    i < d.size ∧ i + len ≤ d.size := by
  have h1 := v.lim
  have h2 := v.three
  unfold limit at h1
  omega

/-- そのまま書く道 -/
theorem opt_lit (d : Array UInt8) (i : Nat) (h : i < d.size) :
    opt d i ≤ litCost (d[i]?.getD 0) + opt d (i + 1) := by
  rw [show opt d i = (entry d i).1 from rfl, entry_lt d i h]
  have := (fold_better (table d (d.size - (i + 1))) (cands d i (min i 32768)).2
    (litCost (d[i]?.getD 0) + costAt (table d (d.size - (i + 1))) 1, .lit (d[i]?.getD 0))).1
  rw [costAt_table d _ i 1 rfl (Nat.le_refl _) (by omega)] at this
  unfold step; dsimp only
  rw [costAt_table d _ i 1 rfl (Nat.le_refl _) (by omega)]
  exact this

/-- 参照する道。どの距離を使っても、表の値はそれ以下 -/
theorem opt_copy (d : Array UInt8) (i len dist : Nat) (v : Valid d i len dist) :
    opt d i ≤ lenCost len + distCost dist + opt d (i + len) := by
  obtain ⟨hi, hil⟩ := valid_size v
  obtain ⟨_, _, full, _⟩ := cands_spec d i (min i 32768) (Nat.le_refl _)
  obtain ⟨dist', hd, hm⟩ := full len dist v (by have := v.back; have := v.near; omega)
  rw [show opt d i = (entry d i).1 from rfl, entry_lt d i hi]
  unfold step; dsimp only
  have := (fold_better (table d (d.size - (i + 1))) (cands d i (min i 32768)).2
    (litCost (d[i]?.getD 0) + costAt (table d (d.size - (i + 1))) 1,
      .lit (d[i]?.getD 0))).2.1 _ hm
  dsimp only at this
  rw [costAt_table d _ i len rfl (by have := v.three; omega) hil] at this
  have := distCost_mono hd
  omega

/-- 表が選んだ道 -/
theorem choice (d : Array UInt8) (i : Nat) (h : i < d.size) :
    (entry d i = (litCost (d[i]?.getD 0) + opt d (i + 1), .lit (d[i]?.getD 0))) ∨
      ∃ len dist, Valid d i len dist ∧
        entry d i = (lenCost len + distCost dist + opt d (i + len), .copy len dist) := by
  rw [entry_lt d i h]
  unfold step; dsimp only
  have c1 := costAt_table d _ i 1 rfl (Nat.le_refl _) (by omega)
  rcases (fold_better (table d (d.size - (i + 1))) (cands d i (min i 32768)).2
    (litCost (d[i]?.getD 0) + costAt (table d (d.size - (i + 1))) 1,
      .lit (d[i]?.getD 0))).2.2 with e | ⟨c, hc, e⟩
  · rw [e, c1]; exact .inl rfl
  · have v := ((cands_spec d i (min i 32768) (Nat.le_refl _)).1 c hc).1
    refine .inr ⟨c.1, c.2, v, ?_⟩
    rw [e, costAt_table d _ i c.1 rfl (by have := v.three; omega) (valid_size v).2]

/-! ## 出力（直近が先頭）とデータの関係 -/

theorem take_succ_rev (l : List UInt8) (i : Nat) (b : UInt8) (h : l[i]? = some b) :
    (l.take (i + 1)).reverse = b :: (l.take i).reverse := by
  rw [List.take_add_one, h]; simp

theorem rev_get (l : List UInt8) (i dist : Nat) (hi : i ≤ l.length) (h1 : 1 ≤ dist)
    (h2 : dist ≤ i) : (l.take i).reverse[dist - 1]? = l[i - dist]? := by
  rw [List.getElem?_reverse (by simp; omega), List.getElem?_take]
  have e : (l.take i).length - 1 - (dist - 1) = i - dist := by simp; omega
  rw [e, ite_eq_left (by omega)]

theorem copy_of_same (d : Array UInt8) (dist len i : Nat) (h1 : 1 ≤ dist) (h2 : dist ≤ i)
    (hl : i + len ≤ d.size) (same : Same d i dist len) :
    Copy len dist (d.toList.take i).reverse (d.toList.take (i + len)).reverse := by
  induction len generalizing i with
  | zero => exact .zero
  | succ n ih =>
    have hi : i < d.size := by omega
    have e0 : d[i]? = d[i - dist]? := by simpa using same 0 (by omega)
    refine .succ (b := d[i]) (by omega) ?_ ?_
    · rw [rev_get _ _ _ (by simp; omega) h1 h2, Array.getElem?_toList, ← e0]
      exact Array.getElem?_eq_getElem hi
    · rw [← take_succ_rev d.toList i d[i] (by simp [hi]), show i + (n + 1) = i + 1 + n by omega]
      refine ih (i + 1) (by omega) (by omega) fun j hj => ?_
      have := same (j + 1) (by omega)
      rwa [show i + 1 + j = i + (j + 1) by omega]

theorem copy_suffix {n back : Nat} {out out' : List UInt8} (h : Copy n back out out') :
    out <:+ out' ∧ out'.length = out.length + n := by
  induction h with
  | zero => exact ⟨List.suffix_refl _, rfl⟩
  | succ _ _ _ ih =>
    exact ⟨List.IsSuffix.trans (List.suffix_cons _ _) ih.1, by rw [ih.2]; simp; omega⟩

/-- 終わりの出力がデータの先頭部分なら、参照はデータの中の一致になっている -/
theorem same_of_copy (d : Array UInt8) {n back : Nat} {out out' : List UInt8}
    (h : Copy n back out out') (suf : out' <:+ d.toList.reverse) (hb : back ≤ out.length) :
    out.length + n ≤ d.size ∧ Same d out.length back n := by
  induction h with
  | zero =>
    have := suf.length_le
    simp at this
    exact ⟨by omega, fun j hj => by omega⟩
  | @succ n back out0 out b h0 hg hc ih =>
    obtain ⟨hle, hs⟩ := ih suf (by simp; omega)
    simp only [List.length_cons] at hle hs
    have pre : b :: out0 <:+ d.toList.reverse := (copy_suffix hc).1.trans suf
    refine ⟨by omega, fun j hj => ?_⟩
    cases j with
    | zero =>
      have p : (b :: out0).reverse <+: d.toList := by
        simpa using (List.reverse_prefix.mpr pre)
      have get : ∀ k < (b :: out0).reverse.length, d[k]? = (b :: out0).reverse[k]? := by
        intro k hk
        obtain ⟨t, ht⟩ := p
        rw [← Array.getElem?_toList, ← ht, List.getElem?_append_left hk]
      have a : d[out0.length]? = some b := by
        rw [get _ (by simp)]; simp
      have c : d[out0.length - back]? = some b := by
        rw [get _ (by simp; omega), List.reverse_cons,
          List.getElem?_append_left (by simp; omega),
          List.getElem?_reverse (by omega)]
        rw [← hg]; congr 1; omega
      simpa using a.trans c.symm
    | succ j =>
      have := hs j (by omega)
      rwa [show out0.length + (j + 1) = out0.length + 1 + j by omega]

theorem body_suffix {lit dist bits out out'} (h : Body lit dist bits out out') : out <:+ out' := by
  induction h with
  | stop _ => exact List.suffix_refl _
  | literal _ _ _ ih => exact (List.suffix_cons _ _).trans ih
  | copy _ _ _ _ _ _ _ _ c _ ih => exact (copy_suffix c).1.trans ih

/-! ## 下界 -/

theorem num_bound {n v : Nat} {bits : List Bool} (h : Num n v bits) :
    bits.length = n ∧ v < 2 ^ n := by
  induction h with
  | zero => simp
  | succ b _ ih =>
    refine ⟨by simp [ih.1], ?_⟩
    have := Bool.toNat_le b
    rw [Nat.pow_succ]; omega

theorem codeword_length {lengths : List Nat} {s l : Nat} {bits : List Bool}
    (h : Codeword lengths s bits) (hl : lengths[s]? = some l) : bits.length = l := by
  cases h with
  | mk h1 _ _ h4 =>
    rw [hl] at h1
    injection h1 with h1
    subst h1
    simpa using (num_bound h4).1

theorem lit_length {s : Nat} {bits : List Bool} (h : Codeword fixedLit s bits) (hs : s < 286) :
    bits.length = litLen s := codeword_length h (lit_some s hs)

/-- どんな固定ハフマンのブロックの中身も、表の値の差より短くならない -/
theorem body_lower (d : Array UInt8) {bits out out'}
    (h : Body fixedLit fixedDist bits out out') (suf : out' <:+ d.toList.reverse) :
    opt d out.length + 7 ≤ bits.length + opt d out'.length := by
  induction h with
  | stop c =>
    rw [lit_length c (by omega), show litLen 256 = 7 by native_decide]
    omega
  | @literal s code bits out0 out hs c b ih =>
    have pre : s.toUInt8 :: out0 <:+ d.toList.reverse := (body_suffix b).trans suf
    have p : (s.toUInt8 :: out0).reverse <+: d.toList := by simpa using List.reverse_prefix.mpr pre
    have a : d[out0.length]? = some s.toUInt8 := by
      obtain ⟨t, ht⟩ := p
      rw [← Array.getElem?_toList, ← ht, List.getElem?_append_left (by simp)]; simp
    have hi : out0.length < d.size := (Array.getElem?_eq_some_iff.mp a).1
    have := opt_lit d out0.length hi
    have hn : s.toUInt8.toNat = s := by
      rw [show s.toUInt8 = UInt8.ofNat s from rfl, UInt8.toNat_ofNat']; omega
    rw [a, Option.getD_some, litCost, hn] at this
    have := ih suf
    rw [List.length_cons] at this
    rw [List.length_append, lit_length c (by omega)]
    omega
  | @copy s base extra code v x dc distBase distExtra dcode dv y bits out0 out1 out
      hs hlc c nx hdc cd ny hb cp b ih =>
    have hk : s - 257 < 29 := by
      have := (List.getElem?_eq_some_iff.mp hlc).1
      simpa [lenCodes] using this
    have hdk : dc < 30 := by
      have := (List.getElem?_eq_some_iff.mp hdc).1
      simpa [distCodes] using this
    have e1 : lenEntry (s - 257) = (base, extra) := by simp [lenEntry, hlc]
    have e2 : distEntry dc = (distBase, distExtra) := by simp [distEntry, hdc]
    obtain ⟨xl, xv⟩ := num_bound nx
    obtain ⟨yl, yv⟩ := num_bound ny
    have hex : extra ≤ 5 := by simpa [e1] using len_extra_le _ hk
    have hv32 : v < 32 := Nat.lt_of_lt_of_le xv (Nat.pow_le_pow_right (by omega) hex)
    have L := len_read _ hk v hv32 (by rw [e1]; exact xv)
    have D := dist_read _ hdk dv (by rw [e2]; exact yv)
    rw [e1] at L; rw [e2] at D
    dsimp only at L D
    rw [show 257 + (s - 257) = s by omega] at L
    have hs' : s < 286 := by omega
    have S := same_of_copy d cp ((body_suffix b).trans suf) hb
    have len1 := (copy_suffix cp).2
    have valid : Valid d out0.length (base + v) (distBase + dv) :=
      ⟨L.1, by unfold limit; omega, D.1, D.2.1, hb, S.2⟩
    have := opt_copy d _ _ _ valid
    rw [← len1] at this
    have := ih suf
    have dl : dcode.length = 5 := codeword_length cd (dist_code_ok dc hdk).1
    simp only [List.length_append, lit_length c hs', xl, dl, yl]
    omega

theorem blocks_lower (d : Array UInt8) {bits out out'} (h : FixedBlocks bits out out')
    (suf : out' <:+ d.toList.reverse) :
    opt d out.length + 10 ≤ bits.length + opt d out'.length := by
  induction h with
  | final f t b =>
    have := body_lower d b suf
    simp only [List.length_append, (num_bound f).1, (num_bound t).1]
    omega
  | @more f t b rest out0 out1 out nf nt nb hr ih =>
    have suffix : ∀ {bits a c}, FixedBlocks bits a c → a <:+ c := by
      intro bits a c h
      induction h with
      | final _ _ b => exact body_suffix b
      | more _ _ b _ ih => exact (body_suffix b).trans ih
    have := body_lower d nb ((suffix hr).trans suf)
    have := ih suf
    simp only [List.length_append, (num_bound nf).1, (num_bound nt).1]
    omega

/-! ## 上界: 表のとおりに書けば、ちょうどその長さになる -/

theorem code_spec (lengths : List Nat) (s l : Nat) (h : lengths[s]? = some l) (h0 : 0 < l)
    (h15 : l ≤ 15) (hb : firstCode lengths l + (lengths.take s).count l < 2 ^ l) :
    Codeword lengths s (code lengths s) ∧ (code lengths s).length = l := by
  unfold code
  simp only [h, Option.getD_some]
  exact ⟨.mk h h0 h15 (num_spec _ _ hb), by simp [natBits]⟩

theorem lit_code (s : Nat) (h : s < 286) :
    Codeword fixedLit s (code fixedLit s) ∧ (code fixedLit s).length = litLen s :=
  let ⟨a, b, c⟩ := lit_code_ok s h
  code_spec _ _ _ (lit_some s h) a b c

theorem dist_code' (s : Nat) (h : s < 30) :
    Codeword fixedDist s (code fixedDist s) ∧ (code fixedDist s).length = 5 :=
  let ⟨a, b⟩ := dist_code_ok s h
  code_spec _ _ _ a (by omega) (by omega) b

theorem natBits_length (v n : Nat) : (natBits v n).length = n := by simp [natBits]

theorem parse_body (d : Array UInt8) (fuel i : Nat) (hi : i ≤ d.size) (hf : d.size - i ≤ fuel) :
    let bits := (walk (table d d.size).toArray fuel i).flatMap tokenBits ++ code fixedLit 256
    Body fixedLit fixedDist bits (d.toList.take i).reverse d.toList.reverse ∧
      bits.length = opt d i + 7 := by
  have size : (table d d.size).toArray.size = d.size + 1 := by
    have : ∀ k, (table d k).length = k + 1 := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => simp [table, ih]
    simp [this]
  have done : i = d.size →
      Body fixedLit fixedDist (code fixedLit 256) (d.toList.take i).reverse d.toList.reverse ∧
        (code fixedLit 256).length = opt d i + 7 := by
    intro e
    subst e
    rw [List.take_of_length_le (by simp), opt_end]
    exact ⟨.stop (lit_code 256 (by omega)).1,
      (lit_code 256 (by omega)).2.trans (by native_decide)⟩
  induction fuel generalizing i with
  | zero => simpa [walk] using done (by omega)
  | succ fuel ih =>
    rw [walk]
    split
    case isFalse h => simpa using done (by omega)
    case isTrue h =>
    have hlt : i < d.size := by omega
    have get : (table d d.size).toArray[i]?.getD (0, .lit 0) = entry d i := by
      rw [List.getElem?_toArray, table_get d _ i hi]; rfl
    simp only [get, List.flatMap_cons, List.append_assoc]
    have next : ∀ j, i < j → j ≤ d.size →
        let bits := (walk (table d d.size).toArray fuel j).flatMap tokenBits ++ code fixedLit 256
        Body fixedLit fixedDist bits (d.toList.take j).reverse d.toList.reverse ∧
          bits.length = opt d j + 7 := by
      intro j h1 h2
      refine ih j h2 (by omega) fun e => ?_
      subst e
      rw [List.take_of_length_le (by simp), opt_end]
      exact ⟨.stop (lit_code 256 (by omega)).1,
        (lit_code 256 (by omega)).2.trans (by native_decide)⟩
    rcases choice d i hlt with e | ⟨len, dist, v, e⟩
    · have b : d[i]?.getD 0 = d[i] := by simp [hlt]
      rw [b] at e
      have ho : opt d i = litCost d[i] + opt d (i + 1) := by rw [opt, e]
      obtain ⟨body, size'⟩ := next (i + 1) (by omega) (by omega)
      rw [take_succ_rev d.toList i d[i] (by simp [hlt])] at body
      have n256 : d[i].toNat < 256 := d[i].toNat_lt
      have cw := lit_code d[i].toNat (by omega)
      simp only [e, width, tokenBits]
      refine ⟨.literal n256 cw.1 ?_, ?_⟩
      · rwa [show d[i].toNat.toUInt8 = d[i] from UInt8.ofNat_toNat]
      · rw [List.length_append, cw.2, size', ho, litCost]; omega
    · have ho : opt d i = lenCost len + distCost dist + opt d (i + len) := by rw [opt, e]
      have h3 := v.three
      have hil := (valid_size v).2
      have hl : len < 259 := by have := v.lim; unfold limit at this; omega
      obtain ⟨body, size'⟩ := next (i + len) (by omega) hil
      obtain ⟨hk, lb, lx⟩ := len_write len hl h3
      obtain ⟨hdk, db, dx⟩ := dist_write dist (by have := v.near; omega) v.pos
      have cw := lit_code (257 + lenIdx len) (by omega)
      have cd := dist_code' (distIdx dist) hdk
      have el : (lenEntry (lenIdx len)).1 + (len - (lenEntry (lenIdx len)).1) = len := by omega
      have ed : (distEntry (distIdx dist)).1 + (dist - (distEntry (distIdx dist)).1) = dist := by
        omega
      have cp := copy_of_same d dist len i v.pos v.back hil v.same
      simp only [e, width, tokenBits, List.append_assoc]
      refine ⟨?_, ?_⟩
      · have h := Body.copy (lit := fixedLit) (dist := fixedDist) (s := 257 + lenIdx len)
          (d := distIdx dist) (base := (lenEntry (lenIdx len)).1)
          (extra := (lenEntry (lenIdx len)).2) (v := len - (lenEntry (lenIdx len)).1)
          (distBase := (distEntry (distIdx dist)).1) (distExtra := (distEntry (distIdx dist)).2)
          (dv := dist - (distEntry (distIdx dist)).1) (out0 := (d.toList.take i).reverse)
          (out1 := (d.toList.take (i + len)).reverse) (out := d.toList.reverse)
          (by omega) (by rw [Nat.add_sub_cancel_left]; exact len_some _ hk) cw.1 (num_spec _ _ lx)
          (dist_some _ hdk) cd.1 (num_spec _ _ dx)
          (by rw [ed, List.length_reverse, List.length_take, Array.length_toList]
              have := v.back; omega)
          (by rw [el, ed]; exact cp) body
        simpa only [List.append_assoc] using h
      · simp only [List.length_append] at size'
        simp only [List.length_append, cw.2, cd.2, natBits_length, ho, lenCost, distCost]
        omega

/-! ## まとめ -/

/-- `optimalBits` は、固定ハフマンのブロックで `d` を表し、長さは表の値 + 10 -/
theorem optimal_correct (d : Array UInt8) :
    FixedBlocks (optimalBits d) [] d.toList.reverse ∧ (optimalBits d).length = opt d 0 + 10 := by
  obtain ⟨body, len⟩ := parse_body d d.size 0 (Nat.zero_le _) (by omega)
  refine ⟨.final (num_spec 1 1 (by decide)) (num_spec 2 1 (by decide)) body, ?_⟩
  unfold optimalBits parse
  rw [List.length_append, List.length_append, natBits_length, natBits_length, len]
  omega

/-- 固定ハフマンのブロックだけで `d` を表すビット列は、どれも `optimalBits d` 以上の長さ -/
theorem optimal_minimal (d : Array UInt8) (bits : List Bool)
    (h : FixedBlocks bits [] d.toList.reverse) : (optimalBits d).length ≤ bits.length := by
  have := blocks_lower d h (List.suffix_refl _)
  rw [(optimal_correct d).2]
  have e : opt d d.toList.reverse.length = 0 := by
    rw [List.length_reverse, Array.length_toList]; exact opt_end d
  rw [e, List.length_nil] at this
  omega

/-- `FixedBlocks` の列は、仕様の `Blocks` でもある -/
theorem fixed_blocks {bits out out'} (h : FixedBlocks bits out out')
    (v1 : ValidLengths fixedLit) (v2 : ValidLengths fixedDist) (pos : Nat) :
    Blocks pos bits out out' := by
  induction h generalizing pos with
  | final f t b => exact .final f t (.fixed v1 v2 b)
  | more f t b _ ih => exact .more f t (.fixed v1 v2 b) (ih _)

end Hlang.Optimal
