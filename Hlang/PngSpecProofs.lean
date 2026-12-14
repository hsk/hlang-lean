import Hlang.PngSpec
import Hlang.PngProofs
import Hlang.DeflateSpecProofs

/-!
`Hlang.Png.encode` が、仕様 `Hlang.PngSpec.Png` を満たすことの証明。

`encode_sound`: 書き出しに成功したら、その画像とファイルは仕様の関係にある。
-/

namespace Hlang.Png

open Hlang.PngSpec

/-! ## CRC-32 -/

/-- 仕様の 1 ビット分を、関数にしたもの -/
def step (c : UInt32) : UInt32 :=
  if c &&& 1 = 1 then (0xedb88320 : UInt32) ^^^ (c >>> 1) else c >>> 1

def steps : Nat → UInt32 → UInt32
  | 0, c => c
  | n + 1, c => steps n (step c)

theorem and_one (c : UInt32) : c &&& 1 = 0 ∨ c &&& 1 = 1 := by
  have h : (c &&& 1).toNat = c.toNat % 2 := by
    rw [UInt32.toNat_and]; exact Nat.and_one_is_mod _
  rcases Nat.mod_two_eq_zero_or_one c.toNat with h' | h'
  · left; exact UInt32.toNat_inj.mp (by rw [h, h']; rfl)
  · right; exact UInt32.toNat_inj.mp (by rw [h, h']; rfl)

theorem step_spec (c : UInt32) : CrcStep c (step c) := by
  unfold step
  rcases and_one c with h | h
  · rw [if_neg (by rw [h]; decide)]; exact .even h
  · rw [if_pos h]; exact .odd h

theorem steps_spec (n : Nat) (c : UInt32) : CrcSteps n c (steps n c) := by
  induction n generalizing c with
  | zero => exact .zero
  | succ n ih => exact .succ (step_spec c) (ih _)

/-- 1 ビット進める操作は、排他的論理和と交換できる -/
theorem step_xor (x y : UInt32) : step (x ^^^ y) = step x ^^^ step y := by
  have bit : ∀ c : UInt32, step c
      = (c >>> 1) ^^^ (if c &&& 1 = 1 then 0xedb88320 else 0) := by
    intro c
    unfold step
    split
    · rw [UInt32.xor_comm]
    · rw [UInt32.xor_zero]
  have low : (x ^^^ y) &&& 1 = (x &&& 1) ^^^ (y &&& 1) := by
    apply UInt32.toBitVec_inj.mp
    ext i hi
    simp [Bool.and_xor_distrib_right]
  have shift : (x ^^^ y) >>> 1 = (x >>> 1) ^^^ (y >>> 1) := by
    apply UInt32.toBitVec_inj.mp
    ext i hi
    simp
  have key : (if (x ^^^ y) &&& 1 = 1 then (0xedb88320 : UInt32) else 0)
      = (if x &&& 1 = 1 then 0xedb88320 else 0) ^^^ (if y &&& 1 = 1 then 0xedb88320 else 0) := by
    rw [low]
    rcases and_one x with hx | hx <;> rcases and_one y with hy | hy <;> rw [hx, hy] <;> decide
  rw [bit, bit x, bit y, shift, key]
  ac_rfl

theorem steps_xor (n : Nat) (x y : UInt32) : steps n (x ^^^ y) = steps n x ^^^ steps n y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih => simp only [steps, step_xor, ih]

/-- 下の `n` ビットが 0 なら、`n` 回進めるのは右にずらすのと同じ -/
theorem steps_low_zero (n : Nat) (y : UInt32) (h : y.toNat % 2 ^ n = 0) :
    (steps n y).toNat = y.toNat / 2 ^ n := by
  induction n generalizing y with
  | zero => simp [steps]
  | succ n ih =>
    have h2 : y.toNat % 2 = 0 :=
      Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (⟨2 ^ n, Nat.pow_succ'⟩ : 2 ∣ 2 ^ (n + 1))
        (Nat.dvd_of_mod_eq_zero h))
    have low : y &&& 1 = 0 := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_and]
      exact (Nat.and_one_is_mod _).trans h2
    have hs : step y = y >>> 1 := by
      unfold step
      rw [if_neg (by rw [low]; decide)]
    have half : (y >>> 1).toNat = y.toNat / 2 := by
      rw [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl
    have hm : (y >>> 1).toNat % 2 ^ n = 0 := by
      rw [half]
      obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h
      rw [hk, Nat.pow_succ, Nat.mul_right_comm, Nat.mul_div_cancel _ (by omega : 0 < 2)]
      exact Nat.mul_mod_right _ _
    rw [steps, hs, ih _ hm, half, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

theorem crcTable_spec (n : Nat) (h : n < 256) : crcTable[n]! = steps 8 n.toUInt32 := by
  rw [getElem!_pos crcTable n (by simpa [crcTable] using h)]
  simp [crcTable, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    List.range'_succ, steps, step]

/-- 表を 1 回引くのは、8 ビット進めるのと同じ -/
theorem table_step (c : UInt32) (b : UInt8) :
    crcTable[((c ^^^ b.toUInt32) &&& 0xff).toNat]! ^^^ (c >>> 8)
      = steps 8 (c ^^^ b.toUInt32) := by
  have hlow : ((c ^^^ b.toUInt32) &&& 0xff).toNat = (c ^^^ b.toUInt32).toNat % 256 := by
    rw [UInt32.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 8
  have hlt : ((c ^^^ b.toUInt32) &&& 0xff).toNat < 256 := by omega
  have htab := crcTable_spec _ hlt
  have back : ((c ^^^ b.toUInt32) &&& 0xff).toNat.toUInt32 = (c ^^^ b.toUInt32) &&& 0xff := by
    simp [Nat.toUInt32]
  have high : ((c ^^^ b.toUInt32) &&& 0xffffff00).toNat % 2 ^ 8 = 0 := by
    have : (c ^^^ b.toUInt32) &&& 0xffffff00 &&& 0xff = 0 := by
      rw [UInt32.and_assoc, show (0xffffff00 : UInt32) &&& 0xff = 0 by decide, UInt32.and_zero]
    have := congrArg UInt32.toNat this
    rw [UInt32.toNat_and] at this
    exact (Nat.and_two_pow_sub_one_eq_mod _ 8).symm.trans this
  have split : c ^^^ b.toUInt32
      = ((c ^^^ b.toUInt32) &&& 0xff) ^^^ ((c ^^^ b.toUInt32) &&& 0xffffff00) := by
    apply UInt32.toBitVec_inj.mp
    simp only [UInt32.toBitVec_xor, UInt32.toBitVec_and]
    ext i hi
    have : (0xff#32)[i] ^^ (0xffffff00#32)[i] = true := by
      revert i; decide
    simp only [BitVec.getElem_xor, BitVec.getElem_and]
    revert this
    generalize (c.toBitVec[i] ^^ b.toUInt32.toBitVec[i]) = v
    intro this
    have e1 : (UInt32.toBitVec 0xff)[i] = (0xff#32)[i] := rfl
    have e2 : (UInt32.toBitVec 0xffffff00)[i] = (0xffffff00#32)[i] := rfl
    rw [e1, e2]
    revert this
    cases v <;> cases (0xff#32)[i] <;> cases (0xffffff00#32)[i] <;> simp
  have shr : steps 8 ((c ^^^ b.toUInt32) &&& 0xffffff00) = c >>> 8 := by
    apply UInt32.toNat_inj.mp
    rw [steps_low_zero 8 _ high, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    have hb : b.toUInt32.toNat < 256 := by
      rw [UInt8.toNat_toUInt32]; exact b.toNat_lt
    have m : ((c ^^^ b.toUInt32) &&& 0xffffff00).toNat / 2 ^ 8
        = (c ^^^ b.toUInt32).toNat / 2 ^ 8 := by
      have : ((c ^^^ b.toUInt32) &&& 0xffffff00) >>> 8 = (c ^^^ b.toUInt32) >>> 8 := by
        apply UInt32.toBitVec_inj.mp
        simp only [UInt32.toBitVec_shiftRight, UInt32.toBitVec_and]
        ext i hi
        simp only [BitVec.ushiftRight_eq', BitVec.getElem_ushiftRight, BitVec.getLsbD_and]
        have m8 : (UInt32.toBitVec 8 % 32).toNat = 8 := by decide
        rw [m8]
        have e : (UInt32.toBitVec 0xffffff00) = 0xffffff00#32 := rfl
        rw [e]
        by_cases h : 8 + i < 32
        · have : (0xffffff00#32).getLsbD (8 + i) = true := by
            have : ∀ j : Fin 24, (0xffffff00#32).getLsbD (8 + j.val) = true := by decide
            exact this ⟨i, by omega⟩
          rw [this, Bool.and_true]
        · rw [BitVec.getLsbD_of_ge _ _ (by omega), Bool.false_and]
      have := congrArg UInt32.toNat this
      rwa [UInt32.toNat_shiftRight, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
        Nat.shiftRight_eq_div_pow] at this
    rw [m, UInt32.toNat_xor]
    change (c.toNat ^^^ b.toUInt32.toNat) / 2 ^ 8 = c.toNat / 2 ^ 8
    rw [Nat.xor_div_two_pow, Nat.div_eq_of_lt (show b.toUInt32.toNat < 2 ^ 8 from hb),
      Nat.xor_zero]
  rw [htab, back]
  conv => rhs; rw [split, steps_xor, shr]

theorem crcFrom_spec (b : ByteArray) (i n : Nat) (c : UInt32) (h : i + n ≤ b.size) :
    CrcBytes ((b.data.toList.drop i).take n) c (crcFrom b i n c) := by
  induction n generalizing i c with
  | zero => simp only [List.take_zero, crcFrom]; exact .nil
  | succ n ih =>
    have hi : i < b.data.toList.length := by simp; omega
    have hb : b[i]! = b.data.toList[i] := by
      rw [getElem!_pos b i (by omega)]; rfl
    rw [List.drop_eq_getElem_cons hi, List.take_succ_cons, crcFrom, table_step, ← hb]
    exact .cons (steps_spec 8 _) (ih (i + 1) _ (by omega))

theorem crc32_spec (b : ByteArray) : Crc b.data.toList (crc32 b 0 b.size) := by
  have h := crcFrom_spec b 0 b.size 0xffffffff (by omega)
  rw [List.drop_zero, List.take_of_length_le (by simp)] at h
  exact .mk h

/-! ## チャンク -/

theorem chunk_spec (type : String) (body : ByteArray) (h : body.size < 2 ^ 31) :
    Chunk type.toUTF8.data.toList body.data.toList (chunkBytes type body).data.toList := by
  have hn : body.size.toUInt32.toNat = body.data.toList.length := by
    simp [Nat.toUInt32]; omega
  have e : (chunkBytes type body).data.toList
      = (be body.size.toUInt32).data.toList ++ type.toUTF8.data.toList ++ body.data.toList
        ++ (be (crc32 (type.toUTF8 ++ body) 0 (type.toUTF8 ++ body).size)).data.toList := by
    simp [chunkBytes, ByteArray.data_append, List.append_assoc]
  rw [e]
  refine .mk (by simpa using h) (by have := be_spec body.size.toUInt32; rwa [hn] at this) ?_ (be_spec _)
  have := crc32_spec (type.toUTF8 ++ body)
  simpa [ByteArray.data_append] using this

/-! ## フィルタ -/

theorem paeth_spec (a b c : UInt8) : Paeth a b c (paeth a b c) := by
  have ha : ((a.toNat : Int) + b.toNat - c.toNat - a.toNat).natAbs = distA a b c := by
    unfold distA; congr 1; omega
  have hb : ((a.toNat : Int) + b.toNat - c.toNat - b.toNat).natAbs = distB a b c := by
    unfold distB; congr 1; omega
  have hc : ((a.toNat : Int) + b.toNat - c.toNat - c.toNat).natAbs = distC a b c := by
    unfold distC; congr 1; omega
  unfold paeth
  dsimp only
  rw [ha, hb, hc]
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact .left h.1 h.2
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    split
    · rename_i h'
      exact .up (by omega) h'
    · rename_i h'
      exact .corner (by omega) (by omega)

theorem predict_spec (f : Nat) (hf : f ≤ 4) (a b c : UInt8) :
    Predict f a b c (predict f a b c) := by
  match f, hf with
  | 0, _ => exact .none
  | 1, _ => exact .sub
  | 2, _ => exact .up
  | 3, _ => exact .average
  | 4, _ => exact .paeth (paeth_spec a b c)

theorem filterType_spec (f : Nat) (hf : f ≤ 4) : FilterType f := by
  match f, hf with
  | 0, _ => exact .none
  | 1, _ => exact .sub
  | 2, _ => exact .up
  | 3, _ => exact .average
  | 4, _ => exact .paeth

/-- 1 バイトずつ正しければ、行全体が `Line` を満たす -/
theorem line_of_get (f : Nat) (xs as bs cs ys : List UInt8) (hy : ys.length = xs.length)
    (h : ∀ k, k < xs.length → ∃ x a b c p, xs[k]? = some x ∧ as[k]? = some a ∧
      bs[k]? = some b ∧ cs[k]? = some c ∧ Predict f a b c p ∧ ys[k]? = some (x - p)) :
    Line f xs as bs cs ys := by
  induction xs generalizing as bs cs ys with
  | nil =>
    cases ys with
    | nil => exact .nil
    | cons _ _ => simp at hy
  | cons x xs ih =>
    obtain ⟨x', a, b, c, p, hx, ha, hb, hc, hp, hys⟩ := h 0 (by simp)
    cases as with
    | nil => simp at ha
    | cons a' as =>
    cases bs with
    | nil => simp at hb
    | cons b' bs =>
    cases cs with
    | nil => simp at hc
    | cons c' cs =>
    cases ys with
    | nil => simp at hy
    | cons y ys =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hx ha hb hc hys
    subst hx ha hb hc hys
    refine .cons hp (ih as bs cs ys (by simpa using hy) fun k hk => ?_)
    simpa only [List.getElem?_cons_succ] using h (k + 1) (by simpa using hk)

/-- `y` 行目の画素 -/
def rowOf (data : ByteArray) (rowBytes y : Nat) : List UInt8 :=
  (data.data.toList.drop (y * rowBytes)).take rowBytes

/-- `y` 行目の 1 つ上。最初の行の上は 0 -/
def priorOf (data : ByteArray) (rowBytes y : Nat) : List UInt8 :=
  if y = 0 then List.replicate rowBytes 0 else rowOf data rowBytes (y - 1)

theorem rowOf_length (data : ByteArray) (rb y : Nat) (h : (y + 1) * rb ≤ data.size) :
    (rowOf data rb y).length = rb := by
  rw [Nat.succ_mul] at h
  simp only [rowOf, List.length_take, List.length_drop, Array.length_toList,
    ByteArray.size_data]
  omega

theorem rowOf_get (data : ByteArray) (rb y k : Nat) (h : (y + 1) * rb ≤ data.size) (hk : k < rb) :
    (rowOf data rb y)[k]? = some data[y * rb + k]! := by
  rw [Nat.succ_mul] at h
  have hlt : y * rb + k < data.size := by omega
  unfold rowOf
  rw [List.getElem?_take_of_lt hk, List.getElem?_drop, getElem!_pos data _ hlt]
  rw [Array.getElem?_toList, Array.getElem?_eq_getElem (by simpa using hlt)]
  rfl

/-- 左側に 4 個の 0 を足した列の読み出し -/
theorem shifted_get (l : List UInt8) (k : Nat) (v : Nat → UInt8) (n : Nat)
    (hl : ∀ j, j < n → l[j]? = some (v j)) (hk : k < n) :
    ([0, 0, 0, 0] ++ l)[k]? = some (if k ≥ 4 then v (k - 4) else 0) := by
  match k, hk with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | j + 4, hk =>
    rw [if_pos (by omega), Nat.add_sub_cancel]
    exact hl j (by omega)

theorem line_spec (data : ByteArray) (rb y f : Nat) (hf : f ≤ 4)
    (h : (y + 1) * rb ≤ data.size) :
    Line f (rowOf data rb y) ([0, 0, 0, 0] ++ rowOf data rb y) (priorOf data rb y)
      ([0, 0, 0, 0] ++ priorOf data rb y) ((List.range' 0 rb).map (residual data rb 4 y f)) := by
  have hlen := rowOf_length data rb y h
  have hrow : ∀ j, j < rb → (rowOf data rb y)[j]? = some data[y * rb + j]! :=
    fun j hj => rowOf_get data rb y j h hj
  have hprior : ∀ j, j < rb → (priorOf data rb y)[j]?
      = some (if y > 0 then data[y * rb + j - rb]! else 0) := by
    intro j hj
    unfold priorOf
    split
    · rename_i h0
      rw [if_neg (by omega), List.getElem?_replicate, if_pos hj]
    · rename_i h0
      obtain ⟨y', rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
      have h' : (y' + 1) * rb ≤ data.size := by
        rw [Nat.succ_mul] at h; omega
      rw [Nat.add_sub_cancel, rowOf_get data rb y' j h' hj, if_pos (by omega)]
      congr 2
      rw [Nat.succ_mul]; omega
  refine line_of_get f _ _ _ _ _ (by simp [hlen]) fun k hk => ?_
  rw [hlen] at hk
  refine ⟨_, _, _, _, _, hrow k hk, shifted_get _ k _ rb hrow hk, hprior k hk,
    shifted_get _ k _ rb hprior hk, predict_spec f hf _ _ _, ?_⟩
  rw [List.getElem?_map, List.getElem?_range' hk]
  simp only [Option.map_some, Nat.one_mul, Nat.zero_add, residual, Option.some.injEq]
  have ha : (if k ≥ 4 then data[y * rb + k - 4]! else 0)
      = (if k ≥ 4 then data[y * rb + (k - 4)]! else 0) := by
    split
    · rw [Nat.add_sub_assoc (by omega)]
    · rfl
  have hc : (if k ≥ 4 ∧ y > 0 then data[y * rb + k - rb - 4]! else 0)
      = (if k ≥ 4 then (if y > 0 then data[y * rb + (k - 4) - rb]! else 0) else 0) := by
    by_cases h4 : k ≥ 4 <;> by_cases h0 : y > 0 <;> simp [h4, h0]
    rw [show y * rb + k - rb - 4 = y * rb + (k - 4) - rb by omega]
  rw [ha, hc]

theorem scanlines_spec (data : ByteArray) (rb y n : Nat) (h : (y + n) * rb ≤ data.size) :
    Scanlines ((List.range' y n).map (rowOf data rb)) (priorOf data rb y)
      ((List.range' y n).flatMap (rowList data rb 4)) := by
  induction n generalizing y with
  | zero => exact .nil
  | succ n ih =>
    have hy : (y + 1) * rb ≤ data.size :=
      Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) h
    have next : priorOf data rb (y + 1) = rowOf data rb y := by
      simp [priorOf]
    have tail := ih (y + 1) (by rwa [show y + 1 + n = y + (n + 1) by omega])
    rw [next] at tail
    rw [List.range'_succ, List.map_cons, List.flatMap_cons]
    have hf := chooseFilter_le data rb 4 y
    exact .cons (filterType_spec _ hf) (line_spec data rb y _ hf hy) tail

theorem rows_spec (data : ByteArray) (rb y n : Nat) (hrb : 0 < rb)
    (h : (y + n) * rb = data.size) :
    Rows rb (data.data.toList.drop (y * rb)) ((List.range' y n).map (rowOf data rb)) := by
  induction n generalizing y with
  | zero =>
    rw [List.drop_of_length_le (by simp [← h])]
    exact .nil
  | succ n ih =>
    have hy : (y + 1) * rb ≤ data.size := by
      rw [← h]; exact Nat.mul_le_mul_right _ (by omega)
    have hlen := rowOf_length data rb y hy
    have split : data.data.toList.drop (y * rb)
        = rowOf data rb y ++ data.data.toList.drop ((y + 1) * rb) := by
      rw [Nat.succ_mul, ← List.drop_drop]
      exact (List.take_append_drop rb _).symm
    rw [split, List.range'_succ, List.map_cons]
    exact .cons (by intro e; rw [e] at hlen; simp at hlen; omega) hlen
      (ih (y + 1) (by rwa [show y + 1 + n = y + (n + 1) by omega]))

/-! ## 全体 -/

/-- 書き出しに成功したら、画像とファイルは仕様の関係にある -/
theorem encode_sound (img : Image) (file : ByteArray) (h : encode img = .ok file) :
    PngSpec.Png DeflateSpec.Zlib img.width img.height img.rgba.data.toList file.data.toList := by
  obtain ⟨width, height, rgba⟩ := img
  unfold encode at h
  dsimp only at h ⊢
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · contradiction
  rename_i hdim
  split at h
  · contradiction
  rename_i hlen
  split at h
  · contradiction
  rename_i hbody
  injection h with h
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hdim
  obtain ⟨⟨hw0, hh0⟩, hmax⟩ := hdim
  have hrgba : rgba.size = width * height * 4 := by simpa using hlen
  have hmaxv : maxPixels = 2 ^ 26 := by decide
  have hwle : width ≤ width * height := Nat.le_mul_of_pos_right _ (by omega)
  have hhle : height ≤ width * height := Nat.le_mul_of_pos_left _ (by omega)
  have hsize : (0 + height) * (width * 4) = rgba.size := by
    rw [hrgba, Nat.zero_add, Nat.mul_comm, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm 4]
  generalize hraw : filterRows rgba (width * 4) 4 0 height
    (ByteArray.emptyWithCapacity ((width * 4 + 1) * height)) = raw at h hbody
  generalize hz : Zlib.compress raw = body at h hbody
  have rawlist : raw.data.toList = (List.range' 0 height).flatMap (rowList rgba (width * 4) 4) := by
    rw [← hraw, filterRows_toList]
    simp [ByteArray.emptyWithCapacity]
    <;> rfl
  have ihdr : (Zlib.pushBe32 (Zlib.pushBe32 .empty width.toUInt32) height.toUInt32 |>.push 8
      |>.push 6 |>.push 0 |>.push 0 |>.push 0).data.toList
      = (be width.toUInt32).data.toList ++ (be height.toUInt32).data.toList ++ [8, 6, 0, 0, 0] := by
    simp [be, Zlib.pushBe32, ByteArray.data_push, ByteArray.empty, ByteArray.emptyWithCapacity]
    <;> rfl
  have hfile : file.data.toList = PngSpec.signature
      ++ (chunkBytes "IHDR" (Zlib.pushBe32 (Zlib.pushBe32 .empty width.toUInt32) height.toUInt32
            |>.push 8 |>.push 6 |>.push 0 |>.push 0 |>.push 0)).data.toList
      ++ (chunkBytes "IDAT" body).data.toList
      ++ (chunkBytes "IEND" .empty).data.toList := by
    rw [← h, chunk_eq, chunk_eq, chunk_eq]
    have sig : Png.signature.data.toList = PngSpec.signature := rfl
    simp only [ByteArray.data_append, Array.toList_append, sig]
  have tIHDR : "IHDR".toUTF8.data.toList = IHDR := by decide
  have tIDAT : "IDAT".toUTF8.data.toList = IDAT := by decide
  have tIEND : "IEND".toUTF8.data.toList = IEND := by decide
  have hw : width.toUInt32.toNat = width := by simp [Nat.toUInt32]; omega
  have hh : height.toUInt32.toNat = height := by simp [Nat.toUInt32]; omega
  have c1 := chunk_spec "IHDR" (Zlib.pushBe32 (Zlib.pushBe32 .empty width.toUInt32)
    height.toUInt32 |>.push 8 |>.push 6 |>.push 0 |>.push 0 |>.push 0)
    (by simp [Zlib.pushBe32, ByteArray.size_push])
  rw [tIHDR, ihdr] at c1
  have c2 := chunk_spec "IDAT" body (by omega)
  rw [tIDAT] at c2
  have c3 := chunk_spec "IEND" .empty (by decide)
  rw [tIEND] at c3
  rw [hfile]
  refine .mk (by omega) (by omega) (by omega) (by simpa using hrgba)
    (by have := be_spec width.toUInt32; rwa [hw] at this)
    (by have := be_spec height.toUInt32; rwa [hh] at this) c1 (.one c2) c3
    (z := body.data.toList) (raw := raw.data.toList)
    (rows := (List.range' 0 height).map (rowOf rgba (width * 4))) ?_ ?_ ?_
  · rw [← hz]; exact Zlib.compress_sound raw
  · simpa using rows_spec rgba (width * 4) 0 height (by omega) hsize
  · rw [rawlist]
    exact scanlines_spec rgba (width * 4) 0 height (by omega)

end Hlang.Png
