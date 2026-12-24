import Hlang.Jpeg
import Hlang.JpegSpec

/-!
JPEG の実装についての定理。

* `writeBlocks_correct`: 書いたビット列は仕様を満たす
* `readBlocks_spec`: 仕様を満たすどのビット列も、読むと元の係数になる（符号表は何でもよい）
* `parse_write`: 係数をファイルに書いて読むと、元に戻る
* `decode_encode`: 画像を書いて読んだ結果は、`analyze` で量子化した係数だけで決まる
* `quantize_error`: 量子化で失う大きさは、量子化表の値の半分以下
-/

namespace Hlang.Jpeg

open Hlang.JpegSpec

/-! ## ビット列 -/

theorem natBits_eq (v n : Nat) : natBits v n = bitsOf v n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [natBits, bitsOf, ih]

theorem bitsOf_length (v n : Nat) : (bitsOf v n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [bitsOf, ih]

/-- `b` の位置 `p` から `l` が並んでいる -/
def HasBits (b : ByteArray) : (p : Nat) → List Bool → Prop
  | _, [] => True
  | p, x :: l => p < 8 * b.size ∧ bit b p = x ∧ HasBits b (p + 1) l

theorem hasBits_append (b : ByteArray) (l l' : List Bool) (p : Nat) :
    HasBits b p (l ++ l') ↔ HasBits b p l ∧ HasBits b (p + l.length) l' := by
  induction l generalizing p with
  | nil => simp [HasBits]
  | cons x l ih =>
    simp only [List.cons_append, HasBits, ih, List.length_cons, and_assoc]
    rw [show p + 1 + l.length = p + (l.length + 1) by omega]

theorem div_step (v m : Nat) : 2 * (v / 2 ^ (m + 1)) + (v.testBit m).toNat = v / 2 ^ m := by
  rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, Nat.toNat_testBit]
  omega

/-! ## 読む側は、仕様を満たす列を読める -/

theorem codeFrom_read {counts vals len first bits sym} (h : CodeFrom counts vals len first bits sym) :
    ∃ v m, bits = bitsOf v (len + 1 + m) ∧ v < 2 ^ (len + 1 + m) ∧ first * 2 ^ (m + 1) ≤ v ∧
      ∀ (b : ByteArray) (arr : Array UInt8) (index p : Nat), arr.toList.drop index = vals →
        HasBits b p (bitsOf v (m + 1)) →
        readSymbol b arr counts p (v / 2 ^ (m + 1)) first index = .ok (sym, p + (m + 1)) := by
  induction h with
  | @here c cs vals len first j s hj hs hv =>
    refine ⟨2 * first + j, 0, rfl, hv, by omega, ?_⟩
    intro b arr index p ha hb
    obtain ⟨h1, h2, -⟩ := hb
    have e := div_step (2 * first + j) 0
    simp only [Nat.pow_zero, Nat.div_one] at e
    have g : arr[index + j]! = s := by
      rw [← ha, List.getElem?_drop, Array.getElem?_toList] at hs
      simp [getElem!_def, hs]
    simp only [readSymbol, h1, h2, e, ite_true]
    rw [ite_eq_left (by omega), show index + (2 * first + j - 2 * first) = index + j by omega, g]
  | @later c cs vals len first bits sym _ ih =>
    obtain ⟨v, m, e, hv, hf, hr⟩ := ih
    refine ⟨v, m + 1, by rw [e]; congr 1; omega, by rwa [show len + 1 + (m + 1) = len + 1 + 1 + m by omega], ?_, ?_⟩
    · have : first * 2 ^ (m + 1 + 1) = 2 * first * 2 ^ (m + 1) := by rw [Nat.pow_succ (n := 2) (m := m + 1)]; ac_rfl
      rw [this]
      exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) hf
    · intro b arr index p ha hb
      obtain ⟨h1, h2, h3⟩ := hb
      have le : 2 * first + c ≤ v / 2 ^ (m + 1) := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr hf
      simp only [readSymbol, h1, h2, div_step, ite_true]
      rw [ite_eq_right (by omega), hr b arr (index + c) (p + 1) (by rw [← ha, List.drop_drop]) h3]
      congr 2; omega

def Huff.toSpec (h : Huff) : Table := ⟨h.counts, h.vals.toList⟩

theorem read_spec {h : Huff} {bits sym} (c : h.toSpec.Code bits sym) {b : ByteArray} {p : Nat}
    (hb : HasBits b p bits) : h.read b p = .ok (sym, p + bits.length) := by
  obtain ⟨v, m, e, hv, -, hr⟩ := codeFrom_read c
  rw [show 0 + 1 + m = m + 1 by omega] at e hv
  subst e
  have := hr b h.vals 0 p (by simp [Huff.toSpec]) hb
  rw [Nat.div_eq_of_lt hv] at this
  rw [bitsOf_length]
  exact this

theorem readBits_spec (b : ByteArray) (v n p acc : Nat) (h : HasBits b p (bitsOf v n)) :
    readBits b n p acc = .ok (acc * 2 ^ n + v % 2 ^ n, p + n) := by
  induction n generalizing p acc with
  | zero => simp [readBits, Nat.mod_one]
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := h
    simp only [readBits, h1, h2, ite_true]
    rw [ih _ _ h3, Nat.mod_pow_succ, Nat.pow_succ, Nat.add_mul, Nat.toNat_testBit]
    congr 2
    · have : 2 * acc * 2 ^ n = acc * (2 ^ n * 2) := by ac_rfl
      rw [this, Nat.mul_comm (v / 2 ^ n % 2)]; omega
    · omega

theorem readValue_spec {s bits v} (h : Value s bits v) {b : ByteArray} {p : Nat} (hb : HasBits b p bits) :
    readValue b s p = .ok (v, p + bits.length) := by
  cases h with
  | zero => rfl
  | @pos s n h1 h2 =>
    have e := Nat.pow_succ 2 s
    rw [readValue, readBits_spec b _ _ _ _ hb, bitsOf_length, Nat.mod_eq_of_lt h2]
    simp only [Nat.zero_mul, Nat.zero_add, extend]
    rw [ite_eq_right (by omega)]
  | @neg s n h1 h2 =>
    have e := Nat.pow_succ 2 s
    rw [readValue, readBits_spec b _ _ _ _ hb, bitsOf_length, Nat.mod_eq_of_lt (by omega)]
    simp only [Nat.zero_mul, Nat.zero_add, extend]
    rw [ite_eq_left (by omega)]
    have c : ((2 ^ (s + 1) : Nat) : Int) = (2 : Int) ^ (s + 1) := by simp
    congr 2
    omega

theorem pushZeros_eq (out : Array Int) (n : Nat) :
    pushZeros out n = out ++ (List.replicate n (0 : Int)).toArray := by
  induction n generalizing out with
  | zero => simp [pushZeros]
  | succ n ih => rw [pushZeros, ih]; apply Array.ext'; simp [List.replicate_succ]

theorem readAc_spec {h : Huff} {bits vs} (a : Ac h.toSpec bits vs) (b : ByteArray) (fuel p : Nat)
    (out : Array Int) (hf : vs.length ≤ fuel) (hb : HasBits b p bits) :
    readAc h b fuel vs.length p out = .ok (out ++ vs.toArray, p + bits.length) := by
  induction a generalizing fuel p out with
  | done => simp [readAc]
  | @eob bits n c hn =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨fuel, rfl⟩ : ∃ m, fuel = m + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    simp only [List.length_replicate, readAc, read_spec c hb]
    simp [pushZeros_eq]
  | @zeros bits more rest c _ ih =>
    have len : (List.replicate 16 (0 : Int) ++ rest).length = (15 + rest.length) + 1 := by simp; omega
    obtain ⟨fuel, rfl⟩ : ∃ m, fuel = m + 1 := ⟨fuel - 1, by omega⟩
    rw [hasBits_append] at hb
    rw [len] at hf ⊢
    simp only [readAc, read_spec c hb.1]
    rw [ite_eq_left trivial, ite_eq_right (by decide), ite_eq_left ⟨trivial, by omega⟩,
      show 15 + rest.length - 15 = rest.length by omega, ih _ _ _ (by omega) hb.2, pushZeros_eq]
    simp [Nat.add_assoc]
  | @coef run s v bits value more rest hr h1 h2 c hv _ ih =>
    obtain ⟨fuel, rfl⟩ : ∃ m, fuel = m + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    rw [List.append_assoc, hasBits_append, hasBits_append] at hb
    have len : (List.replicate run (0 : Int) ++ v :: rest).length = (run + rest.length) + 1 := by simp; omega
    rw [len] at hf ⊢
    simp only [readAc, read_spec c hb.1]
    rw [show (16 * run + s) / 16 = run by omega, show (16 * run + s) % 16 = s by omega,
      ite_eq_right (by omega), ite_eq_left (by omega), readValue_spec hv hb.2.1]
    simp only
    rw [show run + rest.length - run = rest.length by omega, ih _ _ _ (by omega) hb.2.2, pushZeros_eq]
    refine congrArg Except.ok (Prod.ext (Array.ext' ?_) ?_) <;> simp [Nat.add_assoc]

theorem readBlock_spec {s : Slot Huff} {pred bits vs} (h : Block s.dc.toSpec s.ac.toSpec pred bits vs)
    {b : ByteArray} {p : Nat} (hb : HasBits b p bits) :
    readBlock s b pred p = .ok (vs.toArray, p + bits.length) := by
  cases h with
  | @mk size d bits value more rest h1 c hv a len =>
    rw [List.append_assoc, hasBits_append, hasBits_append] at hb
    simp only [readBlock, read_spec c hb.1, h1, ite_true, readValue_spec hv hb.2.1]
    have := readAc_spec a b 63 _ ((Array.emptyWithCapacity 64).push (pred + d)) (by omega) hb.2.2
    rw [len] at this
    rw [this]
    simp [Nat.add_assoc]

/-! ## 走査 -/

/-- 成分ごとの直前の DC を、番号から値への関数とみる -/
def predOf (preds : Array Int) : Nat → Int := fun i => preds[i]!

theorem predOf_set (preds : Array Int) (i : Nat) (v : Int) (h : i < preds.size) :
    predOf (preds.set! i v) = update (predOf preds) i v := by
  funext j
  simp only [predOf, update, getElem!_def, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  by_cases e : j = i
  · subst e; simp [h]
  · simp [e, Ne.symm e]

def specOrder (order : List (Slot Huff)) : List (Nat × Table × Table) :=
  order.map fun s => (s.comp, s.dc.toSpec, s.ac.toSpec)

/-- 仕様を満たすどのビット列も、読むと元の係数になる -/
theorem readBlocks_spec (order : List (Slot Huff)) (preds : Array Int) (bits : List Bool)
    (blocks : List (List Int)) (h : Scan (specOrder order) (predOf preds) bits blocks)
    (hc : ∀ s ∈ order, s.comp < preds.size) (b : ByteArray) (p : Nat) (hb : HasBits b p bits)
    (out : Array (Array Int)) :
    readBlocks b order preds p out = .ok (out ++ (blocks.map List.toArray).toArray) := by
  induction order generalizing preds bits blocks p out with
  | nil => cases h; simp [readBlocks]
  | cons s order ih =>
    cases h with
    | @cons i dc ac _ _ bits more v vs rest hblock hrest =>
      rw [hasBits_append] at hb
      have e : readBlock s b preds[s.comp]! p = _ := readBlock_spec hblock hb.1
      simp only [readBlocks, e]
      have hs := hc s (by simp)
      rw [← predOf_set _ _ _ hs] at hrest
      rw [show (v :: vs).toArray[0]! = v by simp,
        ih _ _ _ hrest (fun t ht => by simpa using hc t (by simp [ht])) _ hb.2]
      simp

/-! ## 書く側は、仕様を満たす -/

theorem codes_mem {counts vals len first L v sym} (h : (L, v, sym) ∈ codesFrom counts vals len first)
    (hv : v < 2 ^ L) : CodeFrom counts vals len first (natBits v L) sym.toNat := by
  induction counts generalizing vals len first with
  | nil => simp [codesFrom] at h
  | cons c cs ih =>
    simp only [codesFrom, List.mem_append, List.mem_mapIdx] at h
    rcases h with ⟨j, hj, e⟩ | h
    · simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      rw [natBits_eq]
      have := List.length_take_le c vals
      exact .here (by omega) (by simp at hj ⊢) hv
    · exact .later (ih h)

/-- 記号が表にあり、符号がその長さに収まっている -/
def Huff.has (h : Huff) (s : Nat) : Bool :=
  match h.codes.find? (·.2.2.toNat == s) with
  | some (len, code, _) => code < 2 ^ len
  | none => false

theorem find_spec {h : Huff} {s : Nat} (ok : h.has s = true) : h.toSpec.Code (h.find s) s := by
  unfold Huff.has at ok
  unfold Huff.find
  split at ok
  · next len code sym e =>
    have m := List.mem_of_find?_eq_some e
    have q := List.find?_some e
    simp only [beq_iff_eq] at q
    rw [e, ← q]
    exact codes_mem m (by simpa using ok)
  · simp at ok

theorem table_spec {h : Huff} {s : Nat} (hs : s < 256) (ok : h.has s = true) :
    h.toSpec.Code h.table[s]! s := by
  have : h.table[s]! = h.find s := by
    rw [getElem!_pos h.table s (by simp [Huff.table, hs])]
    simp [Huff.table]
  rw [this]; exact find_spec ok

/-- 書くときに使う記号が全部ある -/
def dcOk (h : Huff) : Bool := (List.range 12).all h.has

def acOk (h : Huff) : Bool :=
  h.has 0 && h.has 0xf0 && (List.range 16).all fun r => (List.range' 1 10).all fun s => h.has (16 * r + s)

theorem lumaDc_ok : dcOk lumaDc = true := by decide +kernel
theorem lumaAc_ok : acOk lumaAc = true := by decide +kernel
theorem chromaDc_ok : dcOk chromaDc = true := by decide +kernel
theorem chromaAc_ok : acOk chromaAc = true := by decide +kernel

theorem dc_code {h : Huff} (ok : dcOk h = true) {s : Nat} (hs : s < 12) : h.toSpec.Code h.table[s]! s :=
  table_spec (by omega) (List.all_eq_true.mp ok s (List.mem_range.mpr hs))

theorem ac_code {h : Huff} (ok : acOk h = true) {r s : Nat} (hr : r < 16) (h1 : 1 ≤ s) (h2 : s ≤ 10) :
    h.toSpec.Code h.table[16 * r + s]! (16 * r + s) := by
  simp only [acOk, Bool.and_eq_true] at ok
  refine table_spec (by omega) ?_
  exact List.all_eq_true.mp (List.all_eq_true.mp ok.2 r (List.mem_range.mpr hr)) s
    (List.mem_range'_1.mpr ⟨h1, by omega⟩)

theorem category_le (v : Int) (k : Nat) (h : v.natAbs < 2 ^ k) : category v ≤ k := by
  unfold category
  split
  · omega
  · exact (Nat.log2_lt (by omega)).mpr h

theorem valueBits_spec (v : Int) : Value (category v) (valueBits v) v := by
  by_cases h0 : v = 0
  · subst h0; exact .zero
  · have n0 : v.natAbs ≠ 0 := by omega
    have lo := Nat.log2_self_le n0
    have hi := Nat.lt_log2_self (n := v.natAbs)
    have c : category v = v.natAbs.log2 + 1 := by simp [category, h0]
    unfold valueBits
    simp only [c, natBits_eq]
    by_cases hp : 0 < v
    · have e : ((v.natAbs : Nat) : Int) = v := by omega
      have := Value.pos lo hi
      rw [e] at this
      rwa [ite_eq_left hp, show v.toNat = v.natAbs by omega]
    · have e : -((v.natAbs : Nat) : Int) = v := by omega
      have := Value.neg lo hi
      rw [e] at this
      have c : ((2 ^ (v.natAbs.log2 + 1) : Nat) : Int) = (2 : Int) ^ (v.natAbs.log2 + 1) := by simp
      rwa [ite_eq_right hp, show (v + 2 ^ (v.natAbs.log2 + 1) - 1).toNat =
        2 ^ (v.natAbs.log2 + 1) - 1 - v.natAbs by omega]

theorem runBits_spec {h : Huff} (ok : acOk h = true) {v : Int} (h0 : v ≠ 0) (hv : v.natAbs ≤ 1023)
    {more rest} (a : Ac h.toSpec more rest) (run : Nat) :
    Ac h.toSpec (runBits h.table run v ++ more) (List.replicate run 0 ++ v :: rest) := by
  induction run using Nat.strongRecOn with
  | _ run ih =>
    unfold runBits
    have c1 : 1 ≤ category v := by simp [category, h0]
    have c2 : category v ≤ 10 := category_le v 10 (by omega)
    split
    · next hr => exact .coef hr c1 (by omega) (ac_code ok hr c1 c2) (valueBits_spec v) a
    · next hr =>
      have z : h.toSpec.Code h.table[0xf0]! 0xf0 := by
        simp only [acOk, Bool.and_eq_true] at ok
        exact table_spec (by omega) ok.1.2
      have := Ac.zeros z (ih (run - 16) (by omega))
      rw [← List.append_assoc (List.replicate 16 (0 : Int)), List.replicate_append_replicate,
        show 16 + (run - 16) = run by omega] at this
      rwa [List.append_assoc]

theorem acBits_spec {h : Huff} (ok : acOk h = true) (vs : List Int) (hv : ∀ v ∈ vs, v.natAbs ≤ 1023)
    (run : Nat) : Ac h.toSpec (acBits h.table run vs) (List.replicate run 0 ++ vs) := by
  induction vs generalizing run with
  | nil =>
    cases run with
    | zero => exact .done
    | succ run =>
      have z : h.toSpec.Code h.table[0]! 0 := by
        simp only [acOk, Bool.and_eq_true] at ok
        exact table_spec (by omega) ok.1.1
      rw [List.append_nil]
      exact .eob z (by omega)
  | cons v vs ih =>
    have ih := ih (fun w hw => hv w (by simp [hw]))
    rw [acBits]
    split
    · next e =>
      subst e
      have := ih (run + 1)
      rwa [List.replicate_succ', List.append_assoc] at this
    · next e => exact runBits_spec ok e (hv v (by simp)) (ih 0) run

/-- 書けるブロック -/
structure BlockOk (block : Array Int) : Prop where
  size : block.size = 64
  dc : -1024 ≤ block[0]! ∧ block[0]! ≤ 1023
  ac : ∀ v ∈ block.toList.drop 1, v.natAbs ≤ 1023

theorem blockOk_cons {block : Array Int} (h : BlockOk block) :
    block.toList = block[0]! :: block.toList.drop 1 := by
  have := h.size
  have e : block[0]! = block.toList[0]'(by simp; omega) := by
    rw [getElem!_pos block 0 (by omega)]; simp
  rw [e]
  exact (List.drop_eq_getElem_cons (l := block.toList) (i := 0) (by simp; omega))

theorem blockBits_spec {dc ac : Huff} (hdc : dcOk dc = true) (hac : acOk ac = true) {block : Array Int}
    (h : BlockOk block) {pred : Int} (hp : -1024 ≤ pred ∧ pred ≤ 1023) :
    Block dc.toSpec ac.toSpec pred (blockBits dc.table ac.table pred block)
      (block[0]! :: block.toList.drop 1) := by
  have hd := h.dc
  have c : category (block[0]! - pred) ≤ 11 := category_le _ 11 (by omega)
  have := Block.mk (pred := pred) (dc := dc.toSpec) (by omega) (dc_code hdc (by omega))
    (valueBits_spec (block[0]! - pred)) (acBits_spec hac (block.toList.drop 1) h.ac 0)
    (by simp [h.size])
  rw [show pred + (block[0]! - pred) = block[0]! by omega] at this
  exact this

/-! ## ビットを書く -/

def byteBits (l : List UInt8) : List Bool := l.flatMap fun x => bitsOf x.toNat 8

/-- 書いたビットは `l` -/
structure Holds (w : Writer) (l : List Bool) : Prop where
  n : w.n < 8
  acc : w.acc < 2 ^ w.n
  bits : l = byteBits w.out.data.toList ++ bitsOf w.acc w.n

theorem bitsOf_snoc (a n : Nat) (b : Bool) : bitsOf (2 * a + b.toNat) (n + 1) = bitsOf a n ++ [b] := by
  have low : (2 * a + b.toNat).testBit 0 = b := by cases b <;> simp [Nat.testBit_zero] <;> omega
  have hi (i : Nat) : (2 * a + b.toNat).testBit (i + 1) = a.testBit i := by
    rw [Nat.testBit_succ]; congr 1; cases b <;> simp <;> omega
  induction n with
  | zero => simp [bitsOf, low]
  | succ n ih => rw [bitsOf, ih, hi, bitsOf]; rfl

theorem push_spec {w : Writer} {l} (h : Holds w l) (b : Bool) : Holds (w.push b) (l ++ [b]) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hb : b.toNat ≤ 1 := by cases b <;> simp
  have hp := Nat.pow_succ 2 w.n
  unfold Writer.push
  simp only
  split
  · next e =>
    rw [e] at h2 h3
    refine ⟨by simp, by simp, ?_⟩
    have v : (2 * w.acc + b.toNat).toUInt8.toNat = 2 * w.acc + b.toNat := by
      rw [show (2 * w.acc + b.toNat).toUInt8 = UInt8.ofNat _ from rfl, UInt8.toNat_ofNat']
      exact Nat.mod_eq_of_lt (by omega)
    simp only [ByteArray.data_push, Array.toList_push, byteBits, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, v, bitsOf_snoc, h3, List.append_assoc]
    simp [bitsOf]
  · refine ⟨by simp only; omega, by simp only; omega, ?_⟩
    simp only [bitsOf_snoc, h3, List.append_assoc]

theorem append_spec {w : Writer} {l} (h : Holds w l) (bits : List Bool) :
    Holds (w.append bits) (l ++ bits) := by
  induction bits generalizing w l with
  | nil => simpa [Writer.append] using h
  | cons b bits ih => simpa [Writer.append] using ih (push_spec h b)

theorem append_n (w : Writer) (h : w.n < 8) (bits : List Bool) :
    (w.append bits).n = (w.n + bits.length) % 8 := by
  induction bits generalizing w with
  | nil => simp [Writer.append]; omega
  | cons b bits ih =>
    have e : (w.push b).n = (w.n + 1) % 8 := by unfold Writer.push; simp only; split <;> simp <;> omega
    have := ih (w.push b) (by omega)
    simp only [Writer.append, List.foldl_cons, List.length_cons] at this ⊢
    omega

theorem byteBits_getElem (l : List UInt8) (p : Nat) :
    (byteBits l)[p]? = if p < 8 * l.length then some (l[p / 8]!.toNat.testBit (7 - p % 8)) else none := by
  induction l generalizing p with
  | nil => simp [byteBits]
  | cons x l ih =>
    simp only [byteBits, List.flatMap_cons] at ih ⊢
    by_cases h : p < 8
    · rw [List.getElem?_append_left (by rw [bitsOf_length]; exact h), ite_eq_left (by simp; omega),
        show p / 8 = 0 by omega, show p % 8 = p by omega]
      have : ∀ p < 8, (bitsOf x.toNat 8)[p]? = some (x.toNat.testBit (7 - p)) := by
        intro p hp
        rcases p with _ | _ | _ | _ | _ | _ | _ | _ | p <;> first | rfl | omega
      simpa using this p h
    · rw [List.getElem?_append_right (by rw [bitsOf_length]; omega), bitsOf_length, ih,
        show p / 8 = (p - 8) / 8 + 1 by omega, show (p - 8) % 8 = p % 8 by omega]
      simp only [List.length_cons]
      split <;> split <;> first | omega | simp

theorem hasBits_of (b : ByteArray) (l : List Bool) (p : Nat) (tail : List Bool)
    (h : (byteBits b.data.toList).drop p = l ++ tail) : HasBits b p l := by
  induction l generalizing p with
  | nil => trivial
  | cons x l ih =>
    have g : (byteBits b.data.toList)[p]? = some x := by
      have := congrArg (·[0]?) h
      simpa [List.getElem?_drop] using this
    rw [byteBits_getElem] at g
    split at g
    · next lt =>
      refine ⟨by simpa using lt, ?_, ih (p + 1) ?_⟩
      · simp only [Option.some.injEq] at g
        have h8 : p / 8 < b.size := by simp at lt; omega
        rw [← g, bit, getElem!_pos b (p / 8) h8, getElem!_pos b.data.toList (p / 8) (by simpa using h8)]
        rfl
      · rw [← List.drop_drop, h]; rfl
    · simp at g

theorem finish_spec {w : Writer} {l} (h : Holds w l) : HasBits w.finish 0 l := by
  have f := append_spec h (List.replicate ((8 - w.n) % 8) true)
  have n : (w.append (List.replicate ((8 - w.n) % 8) true)).n = 0 := by
    have := h.n
    rw [append_n _ h.n]; simp; omega
  have b := f.bits
  rw [n] at b
  exact hasBits_of _ l 0 (List.replicate ((8 - w.n) % 8) true) (by rw [List.drop_zero, b]; simp [bitsOf, Writer.finish])

/-- 書くときと読むときで同じ表を使う -/
def Slot.toWrite (s : Slot Huff) : Slot (Array (List Bool)) := ⟨s.comp, s.dc.table, s.ac.table⟩

structure SlotOk (s : Slot Huff) : Prop where
  comp : s.comp < 3
  dc : dcOk s.dc = true
  ac : acOk s.ac = true

/-- 書いたビット列は、仕様を満たす -/
theorem writeBlocks_correct (order : List (Slot Huff)) (blocks : List (Array Int))
    (len : blocks.length = order.length) (hs : ∀ s ∈ order, SlotOk s) (hb : ∀ b ∈ blocks, BlockOk b)
    (preds : Array Int) (size : preds.size = 3)
    (hp : ∀ i, -1024 ≤ predOf preds i ∧ predOf preds i ≤ 1023) (w : Writer) (l : List Bool) (hw : Holds w l) :
    ∃ bits, Scan (specOrder order) (predOf preds) bits (blocks.map Array.toList) ∧
      Holds (writeBlocks (order.map Slot.toWrite) blocks preds w) (l ++ bits) := by
  induction order generalizing blocks preds w l with
  | nil =>
    obtain rfl : blocks = [] := List.eq_nil_of_length_eq_zero len
    exact ⟨[], .nil, by simpa [writeBlocks] using hw⟩
  | cons s order ih =>
    match blocks, len with
    | block :: blocks, len =>
      have so := hs s (by simp)
      have bo := hb block (by simp)
      have one := blockBits_spec so.dc so.ac bo (hp s.comp)
      have set := predOf_set preds s.comp block[0]! (by rw [size]; exact so.comp)
      obtain ⟨bits, h1, h2⟩ := ih blocks (by simpa using len) (fun t ht => hs t (by simp [ht]))
        (fun b h => hb b (by simp [h])) (preds.set! s.comp block[0]!) (by simpa using size)
        (by
          intro i; rw [set]; unfold update
          split
          · exact bo.dc
          · exact hp i)
        _ _ (append_spec hw (blockBits s.dc.table s.ac.table preds[s.comp]! block))
      rw [set] at h1
      refine ⟨_, ?_, by simpa [writeBlocks, Slot.toWrite, List.append_assoc] using h2⟩
      rw [List.map_cons, blockOk_cons bo]
      exact .cons one h1

/-! ## マーカーとの区別 -/

def stuffed (l : List UInt8) : List UInt8 := l.flatMap fun x => if x = 0xff then [x, 0] else [x]

theorem stuffed_length (l : List UInt8) : l.length ≤ (stuffed l).length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [show stuffed (x :: l) = (if x = 0xff then [x, 0] else [x]) ++ stuffed l from rfl,
      List.length_append, List.length_cons]
    split <;> simp only [List.length_cons, List.length_nil] <;> omega

theorem stuff_toList (b : ByteArray) : (stuff b).data.toList = stuffed b.data.toList := by
  have : ∀ (l : List UInt8) (out : ByteArray),
      (l.foldl (fun out x => if x = 0xff then (out.push x).push 0 else out.push x) out).data.toList =
        out.data.toList ++ stuffed l := by
    intro l
    induction l with
    | nil => simp [stuffed]
    | cons x l ih =>
      intro out
      rw [List.foldl_cons, ih]
      split <;> simp_all [stuffed]
  rw [stuff, ← Array.foldl_toList, this]
  simp

theorem at_cons {file : ByteArray} {pos : Nat} {x : UInt8} {t : List UInt8}
    (h : file.data.toList.drop pos = x :: t) :
    pos < file.size ∧ file[pos]! = x ∧ file.data.toList.drop (pos + 1) = t := by
  have lt : pos < file.size := by
    have := congrArg List.length h
    have e : file.data.size = file.size := ByteArray.size_data
    simp at this
    omega
  refine ⟨lt, ?_, by rw [← List.drop_drop, h]; rfl⟩
  have := congrArg (·[0]?) h
  simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero] at this
  rw [getElem!_pos file pos lt]
  have g := List.getElem?_eq_getElem (l := file.data.toList) (i := pos) (by simpa using lt)
  rw [g] at this
  exact Option.some.inj this

theorem unstuff_spec (file : ByteArray) (l : List UInt8) (fuel pos : Nat) (cur : ByteArray)
    (done : Array ByteArray) (h : file.data.toList.drop pos = stuffed l ++ [0xff, 0xd9])
    (hf : l.length < fuel) : unstuff file fuel pos cur done = done.push ⟨cur.data ++ l.toArray⟩ := by
  induction l generalizing fuel pos cur with
  | nil =>
    obtain ⟨fuel, rfl⟩ : ∃ m, fuel = m + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    obtain ⟨a1, a2, a3⟩ := at_cons (x := 0xff) (t := [0xd9]) h
    obtain ⟨b1, b2, -⟩ := at_cons a3
    simp only [unstuff, a2, b2]
    rw [ite_eq_right (by omega), ite_eq_right (by simp), ite_eq_right (by omega)]
    simp
  | cons x l ih =>
    obtain ⟨fuel, rfl⟩ : ∃ m, fuel = m + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    simp only [List.length_cons] at hf
    by_cases e : x = 0xff
    · subst e
      obtain ⟨a1, a2, a3⟩ := at_cons (x := 0xff) (t := 0 :: (stuffed l ++ [0xff, 0xd9]))
        (by rw [h]; simp [stuffed])
      obtain ⟨b1, b2, b3⟩ := at_cons a3
      simp only [unstuff, a2, b2]
      rw [ite_eq_right (by omega), ite_eq_right (by simp), ite_eq_right (by omega), ite_eq_left trivial,
        ih fuel (pos + 2) _ b3 (by omega)]
      simp [ByteArray.data_push]
    · obtain ⟨a1, a2, a3⟩ := at_cons (x := x) (t := stuffed l ++ [0xff, 0xd9])
        (by rw [h]; simp [stuffed, e])
      simp only [unstuff, a2]
      rw [ite_eq_right (by omega), ite_eq_left e, ih fuel (pos + 1) _ a3 (by omega)]
      simp [ByteArray.data_push]

/-! ## 区間 -/

theorem toUInt8_toNat (n : Nat) : n.toUInt8.toNat = n % 256 := by
  rw [show n.toUInt8 = UInt8.ofNat n from rfl, UInt8.toNat_ofNat']

theorem nat16_be16 (n : Nat) (h : n < 65536) : nat16 (n / 256).toUInt8 n.toUInt8 = n := by
  simp only [nat16, toUInt8_toNat]; omega

theorem segment_length (m : UInt8) (body : List UInt8) : (segment m body).length = body.length + 4 := by
  simp [segment, be16]

/-- 区間 1 つを取り出す -/
theorem readSegments_at (file : ByteArray) (fuel pos : Nat) (st : State) (m : UInt8) (body rest : List UInt8)
    (h : file.data.toList.drop pos = segment m body ++ rest) (hm : m ≠ 0xff ∧ m ≠ 0xd9)
    (len : body.length + 2 < 65536) :
    readSegments plain file (fuel + 1) pos st =
      (if m = 0xda then readImage plain file st body (pos + (body.length + 4))
       else match readSegment m body st with
        | .ok st => readSegments plain file fuel (pos + (body.length + 4)) st
        | .error e => .error e) := by
  have size : pos + (body.length + 4) ≤ file.size := by
    have := congrArg List.length h
    have e : file.data.size = file.size := ByteArray.size_data
    simp [segment_length] at this
    omega
  obtain ⟨-, a1, h1⟩ := at_cons (x := 0xff) h
  obtain ⟨-, a2, h2⟩ := at_cons h1
  obtain ⟨-, a3, h3⟩ := at_cons h2
  obtain ⟨-, a4, h4⟩ := at_cons h3
  have h4 : file.data.toList.drop (pos + 4) = body ++ rest := h4
  have ex : (file.extract (pos + 4) (pos + 2 + (body.length + 2))).data.toList = body := by
    rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop, h4]
    exact List.take_left' (by omega)
  simp only [readSegments, a1, a2, a3, a4, nat16_be16 _ len, ex]
  rw [ite_eq_right (by omega), ite_eq_right (by simp), ite_eq_right hm.1, ite_eq_right hm.2,
    ite_eq_right (by omega), show pos + 2 + (body.length + 2) = pos + (body.length + 4) by omega]
  rfl

/-- 画像データ以外の区間 -/
theorem readSegments_step (file : ByteArray) (fuel pos : Nat) (st st' : State) (m : UInt8)
    (body rest : List UInt8) (h : file.data.toList.drop pos = segment m body ++ rest)
    (hm : m ≠ 0xff ∧ m ≠ 0xd9 ∧ m ≠ 0xda) (len : body.length + 2 < 65536)
    (hs : readSegment m body st = .ok st') :
    ∃ pos', file.data.toList.drop pos' = rest ∧
      readSegments plain file (fuel + 1) pos st = readSegments plain file fuel pos' st' := by
  refine ⟨pos + (body.length + 4), ?_, ?_⟩
  · rw [← List.drop_drop, h, List.drop_left' (segment_length ..)]
  · rw [readSegments_at file fuel pos st m body rest h ⟨hm.1, hm.2.1⟩ len, ite_eq_right hm.2.2, hs]

/-- 書ける量子化表 -/
structure QuantOk (q : Array Nat) : Prop where
  size : q.size = 64
  range : ∀ v ∈ q.toList, 1 ≤ v ∧ v ≤ 255

theorem readSegment_quant (id : UInt8) (hid : id.toNat ≤ 3) (q : Array Nat) (h : QuantOk q) (st : State) :
    readSegment 0xdb (quantBody id q) st = .ok { st with quants := (id.toNat, q) :: st.quants } := by
  have len : (q.toList.map Nat.toUInt8).length = 64 := by simp [h.size]
  have back : (q.toList.map Nat.toUInt8).map (·.toNat) = q.toList := by
    rw [List.map_map]
    refine (List.map_congr_left fun v hv => ?_).trans (List.map_id _)
    have := h.range v hv
    simp only [Function.comp, toUInt8_toNat]; show v % 256 = v; omega
  have nz : q.toList.contains 0 = false := by
    rw [Bool.eq_false_iff]; intro c
    have := h.range 0 (by simpa using c); omega
  have r : readQuants (quantBody id q).length (quantBody id q) = .ok [(id.toNat, q)] := by
    rw [quantBody, List.length_cons, readQuants]
    simp only [show id.toNat / 16 = 0 by omega, show id.toNat % 16 = id.toNat by omega, ite_true]
    rw [ite_eq_right (by omega), List.take_of_length_le (by omega), back, nz,
      List.drop_of_length_le (by omega)]
    simp [readQuants]
  simp [readSegment, r]

theorem readSegment_huff (id : UInt8) (h : Huff) (st : State)
    (r : readHuffs (huffBody id h).length (huffBody id h) = .ok [(id.toNat, h)]) :
    readSegment 0xc4 (huffBody id h) st = .ok { st with huffs := (id.toNat, h) :: st.huffs } := by
  simp [readSegment, r]

set_option maxRecDepth 20000 in
theorem read_lumaDc : readHuffs (huffBody 0x00 lumaDc).length (huffBody 0x00 lumaDc) = .ok [(0x00, lumaDc)] := by rfl
set_option maxRecDepth 20000 in
theorem read_lumaAc : readHuffs (huffBody 0x10 lumaAc).length (huffBody 0x10 lumaAc) = .ok [(0x10, lumaAc)] := by rfl
set_option maxRecDepth 20000 in
theorem read_chromaDc : readHuffs (huffBody 0x01 chromaDc).length (huffBody 0x01 chromaDc) = .ok [(0x01, chromaDc)] := by rfl
set_option maxRecDepth 20000 in
theorem read_chromaAc : readHuffs (huffBody 0x11 chromaAc).length (huffBody 0x11 chromaAc) = .ok [(0x11, chromaAc)] := by rfl

theorem readSegment_frame (w h s : Nat) (hw : 0 < w ∧ w < 65536) (hh : 0 < h ∧ h < 65536)
    (size : w * h ≤ Png.maxPixels) (hs : s = 1 ∨ s = 2) (st : State) (hf : st.frame = none)
    (hp : st.progressive = false) :
    readSegment 0xc0 (frameBody w h s) st =
      .ok { st with frame := some ⟨w, h, [(1, s, s, 0), (2, 1, 1, 1), (3, 1, 1, 1)]⟩ } := by
  have r : readFrame (frameBody w h s) = .ok ⟨w, h, [(1, s, s, 0), (2, 1, 1, 1), (3, 1, 1, 1)]⟩ := by
    have c : readFrameComps [1, (17 * s).toUInt8, 0, 2, 0x11, 1, 3, 0x11, 1] =
        .ok [(1, s, s, 0), (2, 1, 1, 1), (3, 1, 1, 1)] := by
      rcases hs with rfl | rfl <;> rfl
    simp only [frameBody, be16, List.cons_append, List.nil_append, readFrame, nat16_be16 _ hw.2,
      nat16_be16 _ hh.2, c]
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by simp),
      ite_eq_right (by omega)]
  simp [readSegment, r, hf, hp]

/-! ## ファイル全体 -/

/-- 3 成分の並び。`s` は輝度の比（1 なら 4:4:4、2 なら 4:2:0） -/
def compsOf (s : Nat) (luma chroma : Array Nat) : List Component :=
  [⟨s, s, luma⟩, ⟨1, 1, chroma⟩, ⟨1, 1, chroma⟩]

/-- `write` で書ける係数 -/
structure Coeffs.Writable (c : Coeffs) (s : Nat) (luma chroma : Array Nat) : Prop where
  width : 0 < c.width ∧ c.width < 65536
  height : 0 < c.height ∧ c.height < 65536
  pixels : c.width * c.height ≤ Png.maxPixels
  sampling : s = 1 ∨ s = 2
  comps : c.comps = compsOf s luma chroma
  luma : QuantOk luma
  chroma : QuantOk chroma
  rgb : c.rgb = false
  count : c.blocks.size =
    (mcuCount c.width c.height c.comps).1 * (mcuCount c.width c.height c.comps).2 * (s * s + 2)
  blocks : ∀ b ∈ c.blocks.toList, BlockOk b

/-- 読むときの、1 つの MCU の並び -/
def slotsOf (s : Nat) (luma chroma : Array Nat) : List (Slot Huff) :=
  layout [(⟨s, s, luma⟩, lumaDc, lumaAc), (⟨1, 1, chroma⟩, chromaDc, chromaAc),
    (⟨1, 1, chroma⟩, chromaDc, chromaAc)]

theorem slots_ok (s : Nat) (hs : s = 1 ∨ s = 2) (luma chroma : Array Nat) :
    (∀ t ∈ slotsOf s luma chroma, SlotOk t) ∧ (slotsOf s luma chroma).length = s * s + 2 ∧
    (slotsOf s luma chroma).map Slot.toWrite =
      layout [(⟨s, s, luma⟩, lumaDcTable, lumaAcTable), (⟨1, 1, chroma⟩, chromaDcTable, chromaAcTable),
        (⟨1, 1, chroma⟩, chromaDcTable, chromaAcTable)] := by
  have a : ∀ i < 3, SlotOk ⟨i, lumaDc, lumaAc⟩ := fun i h => ⟨h, lumaDc_ok, lumaAc_ok⟩
  have b : ∀ i < 3, SlotOk ⟨i, chromaDc, chromaAc⟩ := fun i h => ⟨h, chromaDc_ok, chromaAc_ok⟩
  rcases hs with rfl | rfl
  · refine ⟨?_, rfl, rfl⟩
    intro t ht
    simp [slotsOf, layout] at ht
    rcases ht with rfl | rfl | rfl
    · exact a 0 (by omega)
    · exact b 1 (by omega)
    · exact b 2 (by omega)
  · refine ⟨?_, rfl, rfl⟩
    intro t ht
    simp [slotsOf, layout] at ht
    rcases ht with rfl | rfl | rfl
    · exact a 0 (by omega)
    · exact b 1 (by omega)
    · exact b 2 (by omega)

/-- 画像データの部分だけの往復 -/
theorem readScan_write (order : List (Slot Huff)) (n : Nat) (blocks : Array (Array Int))
    (hs : ∀ t ∈ order, SlotOk t) (len : blocks.size = n * order.length)
    (hb : ∀ b ∈ blocks.toList, BlockOk b) :
    readScan order 0 [(writeBlocks (List.replicate n (order.map Slot.toWrite)).flatten blocks.toList
      #[0, 0, 0] {}).finish] n #[] = .ok blocks := by
  cases n with
  | zero =>
    have : blocks = #[] := Array.eq_empty_of_size_eq_zero (by omega)
    subst this; rfl
  | succ n =>
    have e : (List.replicate (n + 1) (order.map Slot.toWrite)).flatten =
        (List.replicate (n + 1) order).flatten.map Slot.toWrite := by
      rw [List.map_flatten, List.map_replicate]
    have hs' : ∀ t ∈ (List.replicate (n + 1) order).flatten, SlotOk t := by
      intro t ht
      obtain ⟨l, h1, h2⟩ := List.mem_flatten.mp ht
      rw [(List.mem_replicate.mp h1).2] at h2
      exact hs t h2
    have zero : ∀ i, predOf #[0, 0, 0] i = 0 := by
      intro i
      rcases i with _ | _ | _ | i <;> simp [predOf]
    obtain ⟨bits, h1, h2⟩ := writeBlocks_correct (List.replicate (n + 1) order).flatten blocks.toList
      (by simp [len]) hs' hb #[0, 0, 0] rfl (fun i => by rw [zero]; omega) {} []
      ⟨by simp, by simp, by simp [byteBits, bitsOf]⟩
    have r := readBlocks_spec _ _ _ _ h1 (fun s h => (hs' s h).comp) _ 0 (finish_spec h2) #[]
    rw [e]
    simp only [readScan, ite_true, r, Nat.sub_self]
    simp [Function.comp_def]

/-- 係数をファイルに書いて読むと、元に戻る -/
theorem parse_write (c : Coeffs) (s : Nat) (luma chroma : Array Nat) (v : c.Writable s luma chroma) :
    parse (write c) = .ok c := by
  obtain ⟨width, height, comps, rgb, blocks⟩ := c
  obtain ⟨hw, hh, px, hs, rfl, hl, hc, rfl, count, hb⟩ := v
  simp only at hw hh px count hb
  obtain ⟨so, sl, sm⟩ := slots_ok s hs luma chroma
  generalize hf : write _ = file
  simp only [write, compsOf, ← sm] at hf
  generalize hn : (mcuCount width height (compsOf s luma chroma)).1 *
    (mcuCount width height (compsOf s luma chroma)).2 = n at count
  simp only [compsOf] at hn
  rw [hn] at hf
  have scan := readScan_write (slotsOf s luma chroma) n blocks so (by rw [sl]; exact count) hb
  generalize (writeBlocks (List.replicate n ((slotsOf s luma chroma).map Slot.toWrite)).flatten
    blocks.toList #[0, 0, 0] {}).finish = data at hf scan
  have bytes : file.data.toList = 0xff :: 0xd8 :: (segment 0xe0 [0x4a, 0x46, 0x49, 0x46, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0] ++
      (segment 0xdb (quantBody 0 luma) ++ (segment 0xdb (quantBody 1 chroma) ++
      (segment 0xc0 (frameBody width height s) ++ (segment 0xc4 (huffBody 0x00 lumaDc) ++
      (segment 0xc4 (huffBody 0x10 lumaAc) ++ (segment 0xc4 (huffBody 0x01 chromaDc) ++
      (segment 0xc4 (huffBody 0x11 chromaAc) ++ (segment 0xda [3, 1, 0x00, 2, 0x11, 3, 0x11, 0, 63, 0] ++
      (stuffed data.data.toList ++ [0xff, 0xd9])))))))))) := by
    rw [← hf]
    simp [header, stuff_toList, ByteArray.data_append]
  obtain ⟨z1, a1, h1⟩ := at_cons (pos := 0) (by simpa using bytes)
  obtain ⟨z2, a2, h2⟩ := at_cons h1
  have big : ∃ k, file.size = k + 9 := by
    refine ⟨file.size - 9, ?_⟩
    have := congrArg List.length bytes
    simp only [List.length_cons, List.length_append, segment_length] at this
    have e : file.data.toList.length = file.size := by simp
    omega
  obtain ⟨k, hk⟩ := big
  have qlen : ∀ (id : UInt8) q, QuantOk q → (quantBody id q).length + 2 < 65536 := by
    intro id q h; simp [quantBody, h.size]
  unfold parse parseWith
  rw [ite_eq_left ⟨by omega, a1, a2⟩]
  generalize hfuel : file.size = fuel
  obtain rfl : fuel = k + 9 := by omega
  obtain ⟨p1, h3, e1⟩ := readSegments_step file (k + 8) 2 {}
    ⟨[], [], none, 0, true, none, false⟩ _ _ _ h2 (by decide) (by decide) (by simp [readSegment])
  obtain ⟨p2, h4, e2⟩ := readSegments_step file (k + 7) p1 ⟨[], [], none, 0, true, none, false⟩
    ⟨[(0, luma)], [], none, 0, true, none, false⟩ _ _ _ h3 (by decide) (qlen _ _ hl) (readSegment_quant 0 (by decide) luma hl _)
  obtain ⟨p3, h5, e3⟩ := readSegments_step file (k + 6) p2 ⟨[(0, luma)], [], none, 0, true, none, false⟩
    ⟨[(1, chroma), (0, luma)], [], none, 0, true, none, false⟩ _ _ _ h4 (by decide) (qlen _ _ hc) (readSegment_quant 1 (by decide) chroma hc _)
  obtain ⟨p4, h6, e4⟩ := readSegments_step file (k + 5) p3 ⟨[(1, chroma), (0, luma)], [], none, 0, true, none, false⟩
    ⟨[(1, chroma), (0, luma)], [], some ⟨width, height, [(1, s, s, 0), (2, 1, 1, 1), (3, 1, 1, 1)]⟩, 0, true, none, false⟩ _ _ _ h5 (by decide) (by simp [frameBody, be16]) (readSegment_frame width height s hw hh px hs _ (by rfl) (by rfl))
  obtain ⟨p5, h7, e5⟩ := readSegments_step file (k + 4) p4 ⟨[(1, chroma), (0, luma)], [], some ⟨width, height, [(1, s, s, 0), (2, 1, 1, 1), (3, 1, 1, 1)]⟩, 0, true, none, false⟩
    ⟨[(1, chroma), (0, luma)], [(0x00, lumaDc)], some ⟨width, height, [(1, s, s, 0), (2, 1, 1, 1), (3, 1, 1, 1)]⟩, 0, true, none, false⟩ _ _ _ h6 (by decide) (by decide +kernel) (readSegment_huff _ _ _ read_lumaDc)
  obtain ⟨p6, h8, e6⟩ := readSegments_step file (k + 3) p5 ⟨[(1, chroma), (0, luma)], [(0x00, lumaDc)], some ⟨width, height, [(1, s, s, 0), (2, 1, 1, 1), (3, 1, 1, 1)]⟩, 0, true, none, false⟩
    ⟨[(1, chroma), (0, luma)], [(0x10, lumaAc), (0x00, lumaDc)], some ⟨width, height, [(1, s, s, 0), (2, 1, 1, 1), (3, 1, 1, 1)]⟩, 0, true, none, false⟩ _ _ _ h7 (by decide) (by decide +kernel) (readSegment_huff _ _ _ read_lumaAc)
  obtain ⟨p7, h9, e7⟩ := readSegments_step file (k + 2) p6 ⟨[(1, chroma), (0, luma)], [(0x10, lumaAc), (0x00, lumaDc)], some ⟨width, height, [(1, s, s, 0), (2, 1, 1, 1), (3, 1, 1, 1)]⟩, 0, true, none, false⟩
    ⟨[(1, chroma), (0, luma)], [(0x01, chromaDc), (0x10, lumaAc), (0x00, lumaDc)], some ⟨width, height, [(1, s, s, 0), (2, 1, 1, 1), (3, 1, 1, 1)]⟩, 0, true, none, false⟩ _ _ _ h8 (by decide) (by decide +kernel) (readSegment_huff _ _ _ read_chromaDc)
  obtain ⟨p8, h10, e8⟩ := readSegments_step file (k + 1) p7 ⟨[(1, chroma), (0, luma)], [(0x01, chromaDc), (0x10, lumaAc), (0x00, lumaDc)], some ⟨width, height, [(1, s, s, 0), (2, 1, 1, 1), (3, 1, 1, 1)]⟩, 0, true, none, false⟩
    ⟨[(1, chroma), (0, luma)], [(0x11, chromaAc), (0x01, chromaDc), (0x10, lumaAc), (0x00, lumaDc)], some ⟨width, height, [(1, s, s, 0), (2, 1, 1, 1), (3, 1, 1, 1)]⟩, 0, true, none, false⟩ _ _ _ h9 (by decide) (by decide +kernel) (readSegment_huff _ _ _ read_chromaAc)
  rw [e1, e2, e3, e4, e5, e6, e7, e8,
    readSegments_at file k p8 _ _ _ _ h10 (by decide) (by decide), ite_eq_left rfl]
  have h11 : file.data.toList.drop (p8 + (10 + 4)) = stuffed data.data.toList ++ [0xff, 0xd9] := by
    rw [← List.drop_drop, h10]; rfl
  have us := unstuff_spec file data.data.toList (file.size - (p8 + (10 + 4))) (p8 + (10 + 4)) .empty #[] h11 (by
    have := congrArg List.length h11
    have le := stuffed_length data.data.toList
    simp only [List.length_drop, List.length_append, List.length_cons, List.length_nil] at this
    have e : file.data.toList.length = file.size := by simp
    omega)
  have rs : readScanComps 3 [1, 0x00, 2, 0x11, 3, 0x11, 0, 63, 0] = .ok [(1, 0), (2, 0x11), (3, 0x11)] := rfl
  generalize hst : (State.mk [(1, chroma), (0, luma)] _ _ _ _ _ _) = st
  have res : resolve st [(1, s, s, 0), (2, 1, 1, 1), (3, 1, 1, 1)] [(1, 0), (2, 0x11), (3, 0x11)] =
      .ok [(⟨s, s, luma⟩, lumaDc, lumaAc), (⟨1, 1, chroma⟩, chromaDc, chromaAc),
        (⟨1, 1, chroma⟩, chromaDc, chromaAc)] := by subst hst; rfl
  have fr : st.frame = some ⟨width, height, [(1, s, s, 0), (2, 1, 1, 1), (3, 1, 1, 1)]⟩ := by subst hst; rfl
  have np : st.progressive = false := by subst hst; rfl
  have iv : st.interval = 0 := by subst hst; rfl
  have rgb : isRgb st [1, 2, 3] = false := by subst hst; rfl
  have scan' : plain.scan (layout [(⟨s, s, luma⟩, lumaDc, lumaAc), (⟨1, 1, chroma⟩, chromaDc, chromaAc),
      (⟨1, 1, chroma⟩, chromaDc, chromaAc)]) 0 (plain.unstuff file (p8 + (10 + 4))) n = .ok blocks := by
    show readScan _ 0 (unstuff file (file.size - (p8 + (10 + 4))) (p8 + (10 + 4)) .empty #[]).toList n #[] = _
    rw [us]; simpa [slotsOf] using scan
  show readImage plain file st _ (p8 + (10 + 4)) = _
  simp only [readImage, fr, np, show (3 : UInt8).toNat = 3 from rfl, List.length_cons, List.length_nil]
  rw [ite_eq_right (by simp)]
  simp only [rs, res, single, List.map_cons, List.map_nil,
    hn, iv, scan', rgb, compsOf, Bool.and_false]

/-! ## 量子化 -/

/-- 割って丸めてから戻すと、ずれは `d` の半分以下 -/
theorem quantize_error (v : Int) (d : Nat) (hd : 0 < d) : 2 * (v - roundDiv v d * d).natAbs ≤ d := by
  have h1 := Nat.div_add_mod (v.natAbs + d / 2) d
  have h2 := Nat.mod_lt (v.natAbs + d / 2) hd
  have e : (((v.natAbs + d / 2) / d : Nat) : Int) * d = ((d * ((v.natAbs + d / 2) / d) : Nat) : Int) := by
    rw [Int.natCast_mul, Int.mul_comm]
  unfold roundDiv
  simp only
  split
  · rw [Int.neg_mul, e]; omega
  · rw [e]; omega

theorem clampInt_range (lo hi v : Int) (h : lo ≤ hi) : lo ≤ clampInt lo hi v ∧ clampInt lo hi v ≤ hi := by
  unfold clampInt; omega

theorem ofFn_ok (f : Fin 64 → Int) (h0 : -1024 ≤ f 0 ∧ f 0 ≤ 1023) (h : ∀ k, k.val ≠ 0 → (f k).natAbs ≤ 1023) :
    BlockOk (Array.ofFn f) := by
  refine ⟨by simp, by simpa using h0, ?_⟩
  intro v hv
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
  simp at hi
  simp only [List.getElem_drop, Array.getElem_toList, Array.getElem_ofFn]
  exact h _ (by simp)

theorem quantize_ok (q : Array Nat) (d : Array Int) : BlockOk (quantize q d) := by
  refine ofFn_ok _ ?_ ?_
  · simp only [show (0 : Fin 64).val = 0 from rfl, ite_true]
    exact clampInt_range _ _ _ (by decide)
  · intro k hk
    simp only [hk, ite_false]
    have := clampInt_range (-1023) 1023 (roundDiv d[zigzag[k.val]!]! (8 * q[k.val]!)) (by decide)
    omega

theorem dummy_ok {prev : Array Int} (h : BlockOk prev) : BlockOk (dummyBlock prev) := by
  refine ofFn_ok _ ?_ ?_
  · simpa using h.dc
  · intro k hk; simp [hk]

theorem scaleQuant_ok (quality : Nat) (base : List Nat) (h : base.length = 64) :
    QuantOk (scaleQuant quality base) := by
  refine ⟨by simp [scaleQuant, h], ?_⟩
  intro v hv
  simp only [scaleQuant, List.mem_map] at hv
  obtain ⟨b, -, rfl⟩ := hv
  omega

theorem analyzeMcu_ok (subsample : Bool) (ys cbs crs : Plane) (luma chroma : Array Nat) (mx my : Nat) :
    (analyzeMcu subsample ys cbs crs luma chroma mx my).length =
      (if subsample then 2 else 1) * (if subsample then 2 else 1) + 2 ∧
    ∀ b ∈ analyzeMcu subsample ys cbs crs luma chroma mx my, BlockOk b := by
  have a : ∀ f q x y, BlockOk (analyzeBlock f q x y) := fun _ _ _ _ => quantize_ok _ _
  have i : ∀ (p : Prop) [Decidable p] b prev, BlockOk b → BlockOk prev →
      BlockOk (if p then b else dummyBlock prev) := by
    intro p _ b prev h1 h2
    split
    · exact h1
    · exact dummy_ok h2
  cases subsample
  · refine ⟨rfl, ?_⟩
    simp only [analyzeMcu, Bool.false_eq_true, ite_false, List.mem_cons, List.not_mem_nil, or_false]
    rintro b (rfl | rfl | rfl) <;> exact a ..
  · refine ⟨rfl, ?_⟩
    simp only [analyzeMcu, ite_true, List.mem_cons, List.not_mem_nil, or_false]
    have h0 := a ys.extended luma (2 * mx) (2 * my)
    have h1 := i (8 * (2 * mx + 1) < ys.width ∧ 8 * (2 * my) < ys.height) _ _ (a ys.extended luma (2 * mx + 1) (2 * my)) h0
    have h2 := i (8 * (2 * mx) < ys.width ∧ 8 * (2 * my + 1) < ys.height) _ _ (a ys.extended luma (2 * mx) (2 * my + 1)) h1
    have h3 := i (8 * (2 * mx + 1) < ys.width ∧ 8 * (2 * my + 1) < ys.height) _ _ (a ys.extended luma (2 * mx + 1) (2 * my + 1)) h2
    rintro b (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact a ..
    · exact a ..

/-- 書き出せる画像 -/
structure ImageOk (img : Image) : Prop where
  width : 0 < img.width ∧ img.width < 65536
  height : 0 < img.height ∧ img.height < 65536
  pixels : img.width * img.height ≤ Png.maxPixels
  size : img.rgba.size = img.width * img.height * 4

theorem analyze_writable (img : Image) (h : ImageOk img) (quality : Nat) (subsample : Bool) :
    (analyze img quality subsample).Writable (if subsample then 2 else 1)
      (scaleQuant quality lumaQuant) (scaleQuant quality chromaQuant) := by
  refine ⟨h.width, h.height, h.pixels, by cases subsample <;> simp, rfl, scaleQuant_ok _ _ rfl,
    scaleQuant_ok _ _ rfl, rfl, ?_, ?_⟩
  · have flat : ∀ (n k : Nat) (f : Nat → List (Array Int)), (∀ m, (f m).length = k) →
        ((List.range n).flatMap f).length = n * k := by
      intro n k f hf
      induction n with
      | zero => simp
      | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp [hf, Nat.succ_mul]
    simp only [analyze, List.size_toArray]
    exact flat _ _ _ fun m => (analyzeMcu_ok ..).1
  · intro b hb
    simp only [analyze, List.mem_flatMap] at hb
    obtain ⟨m, -, hb⟩ := hb
    exact (analyzeMcu_ok ..).2 b hb

theorem encodeError_none (img : Image) (h : ImageOk img) : encodeError img = none := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩, e, f⟩ := h
  rw [encodeError, ite_eq_right (by omega), ite_eq_right (by omega)]

theorem encode_eq (img : Image) (h : ImageOk img) (quality : Nat) (subsample : Bool) :
    encode img quality subsample = .ok (write (analyze img quality subsample)) := by
  rw [encode, encodeError_none img h]

/-- 条件を満たす画像は必ず書き出せる。読んだ結果は、量子化した係数から作った画像と同じ。
つまり、情報が失われるのは `analyze` と `render` だけで、ファイルの読み書きでは何も失われない -/
theorem decode_encode (img : Image) (h : ImageOk img) (quality : Nat) (subsample : Bool) :
    ∃ file, encode img quality subsample = .ok file ∧
      parse file = .ok (analyze img quality subsample) ∧
      decode file = .ok (render (analyze img quality subsample)) := by
  have p := parse_write _ _ _ _ (analyze_writable img h quality subsample)
  exact ⟨_, encode_eq img h quality subsample, p, by rw [decode, p]⟩

/-- 大きさは変わらない -/
theorem decode_size (img : Image) (h : ImageOk img) (quality : Nat) (subsample : Bool) :
    ∃ file img', encode img quality subsample = .ok file ∧ decode file = .ok img' ∧
      img'.width = img.width ∧ img'.height = img.height := by
  obtain ⟨f, h1, -, h3⟩ := decode_encode img h quality subsample
  exact ⟨f, _, h1, h3, rfl, rfl⟩

end Hlang.Jpeg
