import Hlang.JpegProofs
import Hlang.JpegProgressive

/-!
プログレッシブについての定理。

* `stepBlock_spec`: 仕様を満たすビット列なら、1 つのブロックに 1 回の走査を正しく重ねる
* `stepBlocks_spec`: 走査 1 区間で、画像全体のブロックが仕様どおりに変わる
* `parse_writeChecked`: 係数をプログレッシブのファイルに書いて読むと、元に戻る
* `decode_encodeProgressive`: 画像を書いて読んだ結果は、ベースラインで書いたときと同じ
-/

namespace Hlang.Jpeg

open Hlang.JpegSpec

theorem readRun_spec {b : ByteArray} {n run p : Nat} (hn : n < 2 ^ run) (hb : HasBits b p (bitsOf n run)) :
    readRun b run p = .ok (2 ^ run + n, p + run) := by
  simp [readRun, readBits_spec b _ _ _ _ hb, Nat.mod_eq_of_lt hn]

theorem readFirstAc_spec {h : Huff} {al bits vs e} (a : AcFirst h.toSpec al bits vs e) (b : ByteArray)
    (fuel p : Nat) (out : Array Int) (hf : vs.length ≤ fuel) (hb : HasBits b p bits) :
    readFirstAc h b al fuel vs.length p out = .ok (out ++ vs.toArray, e, p + bits.length) := by
  induction a generalizing fuel p out with
  | done => simp [readFirstAc]
  | @eob run n bits m hr c hn hm =>
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    rw [hasBits_append] at hb
    simp only [List.length_replicate, readFirstAc, read_spec c hb.1]
    rw [show 16 * run / 16 = run by omega, show 16 * run % 16 = 0 by omega, ite_eq_left rfl, ite_eq_left hr,
      readRun_spec hn hb.2]
    simp [pushZeros_eq, bitsOf_length, Nat.add_assoc]
  | @zeros bits more rest e c _ ih =>
    have len : (List.replicate 16 (0 : Int) ++ rest).length = (15 + rest.length) + 1 := by simp; omega
    obtain ⟨fuel, rfl⟩ : ∃ m, fuel = m + 1 := ⟨fuel - 1, by omega⟩
    rw [hasBits_append] at hb
    rw [len] at hf ⊢
    simp only [readFirstAc, read_spec c hb.1]
    rw [ite_eq_left (by decide), ite_eq_right (by decide), ite_eq_left ⟨by decide, by omega⟩,
      show 15 + rest.length - 15 = rest.length by omega, ih _ _ _ (by omega) hb.2, pushZeros_eq]
    simp [Nat.add_assoc]
  | @coef run s v bits value more rest e hr h1 h2 c hv _ ih =>
    obtain ⟨fuel, rfl⟩ : ∃ m, fuel = m + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    rw [List.append_assoc, hasBits_append, hasBits_append] at hb
    have len : (List.replicate run (0 : Int) ++ v * 2 ^ al :: rest).length = (run + rest.length) + 1 := by
      simp; omega
    rw [len] at hf ⊢
    simp only [readFirstAc, read_spec c hb.1]
    rw [show (16 * run + s) / 16 = run by omega, show (16 * run + s) % 16 = s by omega,
      ite_eq_right (by omega), ite_eq_left (by omega), readValue_spec hv hb.2.1]
    simp only
    rw [show run + rest.length - run = rest.length by omega, ih _ _ _ (by omega) hb.2.2, pushZeros_eq]
    refine congrArg Except.ok (Prod.ext (Array.ext' ?_) (Prod.ext rfl ?_)) <;> simp [Nat.add_assoc]

/-! ## 精度を足す走査 -/

theorem old_cons {old : Array Int} {k : Nat} {c : Int} {t : List Int} (h : old.toList.drop k = c :: t) :
    old[k]! = c ∧ old.toList.drop (k + 1) = t := by
  refine ⟨?_, by rw [← List.drop_drop, h]; rfl⟩
  have := congrArg (·[0]?) h
  simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero, Array.getElem?_toList] at this
  simp [getElem!_def, this]

theorem correct_length {al bits z old new} (h : Correct al bits z old new) : new.length = old.length := by
  induction h <;> simp_all

theorem correctRest_spec {al bits z xs ys} (h : Correct al bits z xs ys) (b : ByteArray) (old : Array Int)
    (k p : Nat) (tail : List Int) (out : Array Int) (ho : old.toList.drop k = xs ++ tail)
    (hb : HasBits b p bits) :
    correctRest b al old xs.length k p out = .ok (out ++ ys.toArray, p + bits.length) := by
  induction h generalizing k p out with
  | nil => simp [correctRest]
  | zero _ ih =>
    obtain ⟨h1, h2⟩ := old_cons ho
    simp only [List.length_cons, correctRest, h1, ite_true]
    rw [ih _ _ _ h2 hb]; simp
  | keep hc _ ih =>
    obtain ⟨h1, h2⟩ := old_cons ho
    obtain ⟨b1, b2, b3⟩ := hb
    simp only [List.length_cons, correctRest, h1, hc, b1, b2, ite_true, ite_false]
    rw [ih _ _ _ h2 b3]; simp [correct]; omega
  | @up bits z c xs ys hc _ ih =>
    obtain ⟨h1, h2⟩ := old_cons ho
    obtain ⟨b1, b2, b3⟩ := hb
    simp only [List.length_cons, correctRest, h1, b1, b2, ite_true]
    rw [ite_eq_right (by omega), ih _ _ _ h2 b3]
    simp [correct, show ¬ c < 0 by omega]; omega
  | down hc _ ih =>
    obtain ⟨h1, h2⟩ := old_cons ho
    obtain ⟨b1, b2, b3⟩ := hb
    simp only [List.length_cons, correctRest, h1, b1, b2, ite_true]
    rw [ite_eq_right (by omega), ih _ _ _ h2 b3]
    simp [correct, hc]; omega

theorem skipZeros_nonzero (b : ByteArray) (al : Nat) (old : Array Int) (n zeros k p : Nat) (out : Array Int)
    (h : old[k]! ≠ 0) (hp : p < 8 * b.size) :
    skipZeros b al old (n + 1) zeros k p out =
      skipZeros b al old n zeros (k + 1) (p + 1) (out.push (correct al old[k]! (bit b p))) := by
  cases zeros <;> rw [skipZeros, ite_eq_right h, ite_eq_left hp]

theorem skipZeros_spec {al bits z xs ys} (h : Correct al bits z xs ys) (b : ByteArray) (old : Array Int)
    (k p : Nat) (tail after : List Int) (out : Array Int) (ho : old.toList.drop k = xs ++ 0 :: (tail ++ after))
    (hb : HasBits b p bits) :
    skipZeros b al old (xs.length + tail.length + 1) z k p out =
      .ok (tail.length, k + xs.length + 1, p + bits.length, out ++ ys.toArray) := by
  induction h generalizing k p out with
  | nil =>
    obtain ⟨h1, h2⟩ := old_cons ho
    simp [skipZeros, h1]
  | @zero bits z xs ys _ ih =>
    obtain ⟨h1, h2⟩ := old_cons ho
    rw [List.length_cons, show xs.length + 1 + tail.length + 1 = (xs.length + tail.length + 1) + 1 by omega]
    rw [skipZeros, h1, ite_eq_left rfl]
    rw [ih _ _ _ h2 hb]; simp; omega
  | @keep bits z c xs ys hc _ ih =>
    obtain ⟨h1, h2⟩ := old_cons ho
    obtain ⟨b1, b2, b3⟩ := hb
    rw [List.length_cons, show xs.length + 1 + tail.length + 1 = (xs.length + tail.length + 1) + 1 by omega]
    rw [skipZeros_nonzero _ _ _ _ _ _ _ _ (by rw [h1]; exact hc) b1, h1, b2, ih _ _ _ h2 b3]; simp [correct]; omega
  | @up bits z c xs ys hc _ ih =>
    obtain ⟨h1, h2⟩ := old_cons ho
    obtain ⟨b1, b2, b3⟩ := hb
    rw [List.length_cons, show xs.length + 1 + tail.length + 1 = (xs.length + tail.length + 1) + 1 by omega]
    rw [skipZeros_nonzero _ _ _ _ _ _ _ _ (by rw [h1]; omega) b1, h1, b2, ih _ _ _ h2 b3]
    simp [correct, show ¬ c < 0 by omega]; omega
  | @down bits z c xs ys hc _ ih =>
    obtain ⟨h1, h2⟩ := old_cons ho
    obtain ⟨b1, b2, b3⟩ := hb
    rw [List.length_cons, show xs.length + 1 + tail.length + 1 = (xs.length + tail.length + 1) + 1 by omega]
    rw [skipZeros_nonzero _ _ _ _ _ _ _ _ (by rw [h1]; omega) b1, h1, b2, ih _ _ _ h2 b3]
    simp [correct, hc]; omega

theorem readRefineAc_spec {h : Huff} {al bits xs ys e} (a : AcRefine h.toSpec al bits xs ys e)
    (b : ByteArray) (old : Array Int) (fuel k p : Nat) (tail : List Int) (out : Array Int)
    (hf : xs.length ≤ fuel) (ho : old.toList.drop k = xs ++ tail) (hb : HasBits b p bits) :
    readRefineAc h b al old fuel xs.length k p out = .ok (out ++ ys.toArray, e, p + bits.length) := by
  induction a generalizing fuel k p out with
  | done => simp [readRefineAc]
  | @eob run n z bits fix xs ys hr c hn hx hc =>
    obtain ⟨m, hm⟩ : ∃ m, xs.length = m + 1 :=
      ⟨xs.length - 1, by have := List.length_pos_iff.mpr hx; omega⟩
    obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    rw [List.append_assoc, hasBits_append, hasBits_append, bitsOf_length] at hb
    rw [hm]
    simp only [readRefineAc, read_spec c hb.1]
    rw [show 16 * run / 16 = run by omega, show 16 * run % 16 = 0 by omega, ite_eq_left ⟨rfl, hr⟩,
      readRun_spec hn hb.2.1]
    simp only
    rw [← hm, correctRest_spec hc b old k _ tail out ho hb.2.2]
    simp [bitsOf_length, Nat.add_assoc]
  | @coef run s v bits value fix more xs ys xs' ys' e hr hs c hv hc _ ih =>
    have len : (xs ++ 0 :: xs').length = xs.length + xs'.length + 1 := by simp; omega
    obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    rw [List.append_assoc, List.append_assoc, hasBits_append, hasBits_append, hasBits_append] at hb
    have ho1 : old.toList.drop k = xs ++ 0 :: (xs' ++ tail) := by rw [ho]; simp
    have ho2 : old.toList.drop (k + xs.length + 1) = xs' ++ tail := by
      rw [Nat.add_assoc, ← List.drop_drop, ho1, ← List.drop_drop, List.drop_left' rfl]; rfl
    rw [len] at hf ⊢
    simp only [readRefineAc, read_spec c hb.1]
    rw [show (16 * run + s) / 16 = run by omega, show (16 * run + s) % 16 = s by omega,
      ite_eq_right (by omega), ite_eq_left (by omega), readValue_spec hv hb.2.1]
    simp only
    rw [skipZeros_spec hc b old k _ xs' tail out ho1 hb.2.2.1]
    simp only
    rw [ih _ _ _ _ (by omega) ho2 hb.2.2.2]
    refine congrArg Except.ok (Prod.ext (Array.ext' ?_) (Prod.ext rfl ?_)) <;> simp [Nat.add_assoc]

/-! ## ブロックと走査 -/

def Kind.toSpec : Kind → Part
  | .whole => .whole
  | .dcFirst al => .dcFirst al
  | .dcRefine al => .dcRefine al
  | .acFirst ss se al => .acFirst ss se al
  | .acRefine ss se al => .acRefine ss se al

theorem band_split {block : Array Int} {head band tail : List Int} {ss se : Nat}
    (h : block.toList = head ++ band ++ tail) (h1 : head.length = ss) (h2 : band.length = se + 1 - ss)
    (h3 : ss ≤ se + 1) :
    (block.extract 0 ss).toList = head ∧ (block.extract (se + 1) block.size).toList = tail ∧
      block.toList.drop ss = band ++ tail := by
  have size : block.size = head.length + band.length + tail.length := by
    rw [← Array.length_toList, h]; simp [Nat.add_assoc]
  refine ⟨?_, ?_, ?_⟩
  · rw [Array.toList_extract, List.extract_eq_take_drop, h, List.append_assoc]
    exact List.take_left' (by omega)
  · rw [Array.toList_extract, List.extract_eq_take_drop, h, List.drop_left' (by simp; omega)]
    exact List.take_of_length_le (by omega)
  · rw [h, List.append_assoc, List.drop_left' h1]

/-- 1 つのブロックに、1 回の走査を正しく重ねる -/
theorem stepBlock_spec {kind : Kind} {s : Slot Huff} {pred e bits xs ys pred' e'}
    (h : Step s.dc.toSpec s.ac.toSpec kind.toSpec pred e bits xs ys pred' e') {b : ByteArray} {p : Nat}
    {block : Array Int} (hx : block.toList = xs) (hb : HasBits b p bits)
    (range : ∀ ss se al, kind = .acFirst ss se al ∨ kind = .acRefine ss se al → ss ≤ se) :
    ∃ block', stepBlock kind s b block ⟨pred, e, p⟩ = .ok (block', ⟨pred', e', p + bits.length⟩) ∧
      block'.toList = ys := by
  cases kind with
  | whole =>
    cases h with
    | whole hblock => exact ⟨_, by simp [stepBlock, readBlock_spec hblock hb], rfl⟩
  | dcFirst al =>
    cases h with
    | dcFirst hs c hv =>
      rw [hasBits_append] at hb
      refine ⟨_, by simp only [stepBlock, read_spec c hb.1, hs, ite_true, readValue_spec hv hb.2]
                    rw [List.length_append, Nat.add_assoc], ?_⟩
      simp [hx]
  | dcRefine al =>
    cases h with
    | dcKeep =>
      obtain ⟨b1, b2, -⟩ := hb
      exact ⟨block, by simp [stepBlock, b1, b2], hx⟩
    | dcAdd =>
      obtain ⟨b1, b2, -⟩ := hb
      have := (old_cons (k := 0) (by simpa using hx)).1
      exact ⟨_, by simp only [stepBlock, b1, b2, ite_true]; rfl, by simp [hx, this]⟩
  | acFirst ss se al =>
    have r := range ss se al (.inl rfl)
    cases h with
    | acSkip => exact ⟨block, by simp [stepBlock], hx⟩
    | acFirst h1 h2 h3 h4 a =>
      obtain ⟨e1, e2, -⟩ := band_split hx h1 h2 (by omega)
      have := readFirstAc_spec a b 64 p (block.extract 0 ss) (by omega) hb
      rw [h4, h2] at this
      refine ⟨_, by simp only [stepBlock, Nat.lt_irrefl, ite_false, this]; rfl, ?_⟩
      simp only [Array.toList_append, e1, e2]
  | acRefine ss se al =>
    have r := range ss se al (.inr rfl)
    cases h with
    | acCorrect h1 h2 a =>
      obtain ⟨e1, e2, e3⟩ := band_split hx h1 h2 (by omega)
      have := correctRest_spec a b block ss p _ (block.extract 0 ss) e3 hb
      rw [h2] at this
      refine ⟨_, by simp only [stepBlock, Nat.zero_lt_succ, ite_true, this]; rfl, ?_⟩
      simp only [Array.toList_append, e1, e2]
    | acRefine h1 h2 h3 a =>
      obtain ⟨e1, e2, e3⟩ := band_split hx h1 h2 (by omega)
      have := readRefineAc_spec a b block 64 ss p _ (block.extract 0 ss) (by omega) e3 hb
      rw [h2] at this
      refine ⟨_, by simp only [stepBlock, Nat.lt_irrefl, ite_false, this]; rfl, ?_⟩
      simp only [Array.toList_append, e1, e2]

/-- 画像全体のブロックを、番号から係数への関数とみる -/
def blocksOf (blocks : Array (Array Int)) : Nat → List Int := fun i => blocks[i]!.toList

theorem blocksOf_set (blocks : Array (Array Int)) (i : Nat) (v : Array Int) (h : i < blocks.size) :
    blocksOf (blocks.set! i v) = updateBlock (blocksOf blocks) i v.toList := by
  funext j
  simp only [blocksOf, updateBlock, getElem!_def, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  by_cases e : j = i
  · subst e; simp [h]
  · simp [e, Ne.symm e]

/-- 仕様を満たすどのビット列でも、走査 1 区間で、画像全体のブロックが仕様どおりに変わる -/
theorem stepBlocks_spec {kind : Kind}
    (range : ∀ ss se al, kind = .acFirst ss se al ∨ kind = .acRefine ss se al → ss ≤ se)
    (order : List (Nat × Slot Huff)) (preds : Array Int) (e p : Nat) (bits : List Bool)
    (blocks : Array (Array Int)) (new : Nat → List Int) (b : ByteArray)
    (h : Steps kind.toSpec (order.map fun t => (t.1, t.2.comp, t.2.dc.toSpec, t.2.ac.toSpec))
      (predOf preds) e bits (blocksOf blocks) new)
    (hc : ∀ t ∈ order, t.1 < blocks.size ∧ t.2.comp < preds.size) (hb : HasBits b p bits) :
    ∃ blocks', stepBlocks kind b order preds e p blocks = .ok blocks' ∧ blocksOf blocks' = new ∧
      blocks'.size = blocks.size := by
  induction order generalizing preds e p bits blocks with
  | nil => cases h; exact ⟨blocks, rfl, rfl, rfl⟩
  | cons t order ih =>
    obtain ⟨i, s⟩ := t
    cases h with
    | cons hstep hrest =>
      rw [hasBits_append] at hb
      obtain ⟨h1, h2⟩ := hc _ (List.mem_cons_self ..)
      obtain ⟨block, e1, e2⟩ := stepBlock_spec hstep (block := blocks[i]!) rfl hb.1 range
      rw [← e2, ← blocksOf_set _ _ _ h1, ← predOf_set _ _ _ h2] at hrest
      obtain ⟨blocks', r1, r2, r3⟩ := ih _ _ _ _ _ hrest
        (fun t ht => by simpa using hc t (List.mem_cons_of_mem _ ht)) hb.2
      refine ⟨blocks', ?_, r2, by simpa using r3⟩
      have e1 : stepBlock kind s b blocks[i]! ⟨preds[s.comp]!, e, p⟩ = _ := e1
      simp only [stepBlocks, e1, r1]

/-- `scanKind` が受け付けた範囲は、仕様の条件を満たす -/
theorem scanKind_range {prog n ss se ah al kind} (h : scanKind prog n ss se ah al = .ok kind) :
    ∀ ss se al, kind = .acFirst ss se al ∨ kind = .acRefine ss se al → 1 ≤ ss ∧ ss ≤ se ∧ se < 64 := by
  unfold scanKind at h
  intro s t a hk
  repeat' split at h
  all_goals first
    | cases h; done
    | (cases h; rcases hk with hk | hk <;> cases hk <;> omega)

/-! ## 書き出し -/

/-- 返すファイルは、どの場合も元の係数に戻る。読み直して確かめたものか、`parse_write` のもの -/
theorem parse_writeChecked (c : Coeffs) (s : Nat) (luma chroma : Array Nat) (v : c.Writable s luma chroma) :
    parse (writeChecked c) = .ok c := by
  unfold writeChecked
  simp only
  split
  · next c' e =>
    split
    · next same => rw [e, same]
    · exact parse_write c s luma chroma v
  · exact parse_write c s luma chroma v

/-- 条件を満たす画像は必ず書き出せる。読んだ結果は、ベースラインで書いたときと同じ -/
theorem decode_encodeProgressive (img : Image) (h : ImageOk img) (quality : Nat) (subsample : Bool) :
    ∃ file, encodeProgressive img quality subsample = .ok file ∧
      parse file = .ok (analyze img quality subsample) ∧
      decode file = .ok (render (analyze img quality subsample)) := by
  have p := parse_writeChecked _ _ _ _ (analyze_writable img h quality subsample)
  exact ⟨_, by rw [encodeProgressive, encodeError_none img h], p, by rw [decode, p]⟩

end Hlang.Jpeg
