import Hlang.Bmp
import Hlang.BmpSpec

/-!
BMP の実装についての定理。

* `rle_correct`: 書いた列は仕様を満たす
* `rle_minimal`: 仕様を満たすどの列より長くならない
* `rle_decode`: 仕様を満たすどの列も、読むと元の行になる
* `decode_encode`: ファイル全体を書いて読むと元に戻る
* `moves_length`: 1 つの位置で調べる命令は高々 508 通り
-/

namespace Hlang.Bmp

open Hlang.BmpSpec

/-! ## 計算量 -/

theorem moves_length (x : UInt8) (xs : List UInt8) : (moves x xs).length ≤ 508 := by
  have h1 : ((x :: xs).take 255).length ≤ 255 := by simp; omega
  have h2 := (List.takeWhile_sublist (l := (x :: xs).take 255) (· == x)).length_le
  unfold moves
  simp only [List.length_append, List.length_map, List.length_range']
  omega

/-! ## 候補 -/

theorem takeWhile_beq (l : List UInt8) (x : UInt8) (n : Nat)
    (h : n ≤ (l.takeWhile (· == x)).length) : l.take n = List.replicate n x := by
  induction l generalizing n with
  | nil => simp at h; subst h; rfl
  | cons a l ih =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [List.takeWhile_cons] at h
      split at h
      case isFalse => simp at h
      case isTrue e =>
        have : a = x := by simpa using e
        subst this
        rw [List.take_succ_cons, List.replicate_succ, ih n (by simpa using h)]

theorem replicate_le_takeWhile (x : UInt8) (n : Nat) (l : List UInt8) :
    n ≤ ((List.replicate n x ++ l).takeWhile (· == x)).length := by
  induction n with
  | zero => omega
  | succ n ih => simp [List.replicate_succ]

/-- 候補の 1 つは、仕様の命令 -/
structure Good (x : UInt8) (xs : List UInt8) (m : Move) : Prop where
  pos : 1 ≤ m.width
  le : m.width ≤ (x :: xs).length
  item : Item (bytesOf x xs m) ((x :: xs).take m.width)
  cost : m.cost = (bytesOf x xs m).length

theorem good_one (x : UInt8) (xs : List UInt8) : Good x xs ⟨2, 1, false⟩ :=
  ⟨Nat.le_refl _, by simp, .run (n := 1) (v := x) (by omega) (by omega), rfl⟩

theorem moves_good (x : UInt8) (xs : List UInt8) : ∀ m ∈ moves x xs, Good x xs m := by
  intro m hm
  have h1 : ((x :: xs).take 255).length = min 255 (x :: xs).length := List.length_take
  have h2 := (List.takeWhile_sublist (l := (x :: xs).take 255) (· == x)).length_le
  unfold moves at hm
  rcases List.mem_append.mp hm with hm | hm
  · obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hm
    rw [List.mem_range'_1] at hn
    have e : (x :: xs).take n = List.replicate n x := by
      have := takeWhile_beq ((x :: xs).take 255) x n (by omega)
      rwa [List.take_take, Nat.min_eq_left (by omega)] at this
    refine ⟨by dsimp only; omega, by dsimp only; omega, ?_, rfl⟩
    show Item [n.toUInt8, x] ((x :: xs).take n)
    rw [e]
    exact .run (by omega) (by omega)
  · obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hm
    rw [List.mem_range'_1] at hn
    have len : ((x :: xs).take n).length = n := by rw [List.length_take]; omega
    refine ⟨by dsimp only; omega, by dsimp only; omega, ?_, ?_⟩
    · have := Item.absolute (xs := (x :: xs).take n) (pad := List.replicate (n % 2) 0)
        (by omega) (by omega) (by rw [len, List.length_replicate])
      rw [len] at this
      exact this
    · simp only [bytesOf, ite_true, List.length_cons, List.length_append, len,
        List.length_replicate, absCost]
      omega

/-! ## 表 -/

theorem table_get (row : List UInt8) (j : Nat) (h : j ≤ row.length) :
    (table row)[j]? = (table (row.drop j)).head? := by
  induction row generalizing j with
  | nil =>
    simp at h; subst h; rfl
  | cons x xs ih =>
    cases j with
    | zero => simp [table]
    | succ j => simp only [table, List.getElem?_cons_succ, List.drop_succ_cons]
                exact ih j (by simpa using h)

def entry (row : List UInt8) : Entry := (table row).head?.getD (0, [])

theorem after_table (x : UInt8) (xs : List UInt8) (w : Nat) (h1 : 1 ≤ w)
    (h : w ≤ (x :: xs).length) : after (table xs) w = entry ((x :: xs).drop w) := by
  unfold after entry
  obtain ⟨k, rfl⟩ : ∃ k, w = k + 1 := ⟨w - 1, by omega⟩
  rw [Nat.add_sub_cancel, table_get xs k (by simpa using h), List.drop_succ_cons]

theorem entry_cons (x : UInt8) (xs : List UInt8) : entry (x :: xs) = step x xs (table xs) := rfl

theorem fold_spec (rest : List Entry) (ms : List Move) (init : Move) :
    let r := ms.foldl (better rest) init
    let total := fun m : Move => m.cost + (after rest m.width).1
    total r ≤ total init ∧ (∀ m ∈ ms, total r ≤ total m) ∧ (r = init ∨ r ∈ ms) := by
  induction ms generalizing init with
  | nil => simp
  | cons a ms ih =>
    obtain ⟨h1, h2, h3⟩ := ih (better rest init a)
    have hb : (better rest init a).cost + (after rest (better rest init a).width).1 ≤
          init.cost + (after rest init.width).1 ∧
        (better rest init a).cost + (after rest (better rest init a).width).1 ≤
          a.cost + (after rest a.width).1 := by
      unfold better; split <;> omega
    refine ⟨Nat.le_trans h1 hb.1, fun m hm => ?_, ?_⟩
    · rcases List.mem_cons.mp hm with rfl | hm
      · exact Nat.le_trans h1 hb.2
      · exact h2 m hm
    · rcases h3 with h3 | h3
      · rw [List.foldl_cons, h3]
        unfold better; split
        · exact .inr (by simp)
        · exact .inl rfl
      · exact .inr (by simp [h3])

/-- 表の値は長さが合っていて、仕様どおりの行 -/
theorem entry_sound (n : Nat) (row : List UInt8) (h : row.length = n) :
    (entry row).1 = (entry row).2.length ∧ Line (entry row).2 row := by
  induction n using Nat.strongRecOn generalizing row with
  | ind n ih =>
    cases row with
    | nil => exact ⟨rfl, .nil⟩
    | cons x xs =>
      rw [entry_cons]
      unfold step
      dsimp only
      have good : Good x xs ((moves x xs).foldl (better (table xs)) ⟨2, 1, false⟩) := by
        rcases (fold_spec (table xs) (moves x xs) ⟨2, 1, false⟩).2.2 with e | e
        · rw [e]; exact good_one x xs
        · exact moves_good x xs _ e
      generalize (moves x xs).foldl (better (table xs)) ⟨2, 1, false⟩ = m at good ⊢
      rw [after_table x xs m.width good.pos good.le]
      have p := good.pos
      obtain ⟨len, line⟩ := ih ((x :: xs).drop m.width).length
        (by rw [List.length_drop, ← h, List.length_cons]; omega) _ rfl
      refine ⟨by rw [List.length_append, len, good.cost], ?_⟩
      have := Line.cons good.item line
      rwa [List.take_append_drop] at this

theorem line_correct (row : List UInt8) : Line (encodeLine row) row :=
  (entry_sound _ row rfl).2

/-- 仕様の命令 1 つには、同じ長さの候補がある -/
theorem item_move {bytes pixels rest : List UInt8} (h : Item bytes pixels) {x xs}
    (e : pixels ++ rest = x :: xs) :
    ∃ m ∈ moves x xs, m.width = pixels.length ∧ m.cost = bytes.length := by
  have hl : ((x :: xs).take 255).length = min 255 (x :: xs).length := List.length_take
  have len : pixels.length ≤ (x :: xs).length := by rw [← e]; simp
  cases h with
  | @run n v h1 h2 =>
    have ev : v = x := by
      cases n with
      | zero => omega
      | succ n => simp [List.replicate_succ] at e; exact e.1
    subst ev
    refine ⟨⟨2, n, false⟩, List.mem_append_left _ (List.mem_map.mpr ⟨n, ?_, rfl⟩), by simp, rfl⟩
    rw [List.mem_range'_1]
    have : n ≤ (((v :: xs).take 255).takeWhile (· == v)).length := by
      rw [← e, List.take_append, List.take_of_length_le (by simpa using h2)]
      exact replicate_le_takeWhile v n _
    omega
  | @absolute _ pad h3 h255 hp =>
    refine ⟨⟨absCost pixels.length, pixels.length, true⟩,
      List.mem_append_right _ (List.mem_map.mpr ⟨pixels.length, ?_, rfl⟩), rfl, ?_⟩
    · rw [List.mem_range'_1]; omega
    · simp only [List.length_cons, List.length_append, hp, absCost]; omega

theorem line_minimal {bytes row : List UInt8} (h : Line bytes row) :
    (encodeLine row).length ≤ bytes.length := by
  show (entry row).2.length ≤ bytes.length
  rw [← (entry_sound _ row rfl).1]
  induction h with
  | nil => exact Nat.le_refl _
  | @cons b p more rest item _ ih =>
    have pos : 1 ≤ p.length := by cases item with
      | run h1 _ => simpa using h1
      | absolute h3 _ _ => omega
    cases e : p ++ rest with
    | nil =>
      have := congrArg List.length e
      simp at this; simp [this.1] at pos
    | cons x xs =>
      obtain ⟨m, hm, hw, hc⟩ := item_move item e
      rw [entry_cons]
      unfold step
      dsimp only
      have := (fold_spec (table xs) (moves x xs) ⟨2, 1, false⟩).2.1 m hm
      dsimp only at this
      have le : m.width ≤ (x :: xs).length := by rw [hw, ← e]; simp
      rw [after_table x xs m.width (by omega) le, ← e, hw, List.drop_left, hc] at this
      rw [List.length_append]
      omega

/-! ## RLE8 全体 -/

theorem rle_correct (rows : List (List UInt8)) (h : rows ≠ []) : Rle8 rows (encodeRle rows) := by
  induction rows with
  | nil => exact absurd rfl h
  | cons row rows ih =>
    cases rows with
    | nil => exact .last (line_correct row)
    | cons r rs => exact .cons (line_correct row) (by simp) (ih (by simp))

/-- 仕様を満たすどの列よりも、長くならない -/
theorem rle_minimal {rows bytes} (h : Rle8 rows bytes) : (encodeRle rows).length ≤ bytes.length := by
  induction h with
  | last l => have := line_minimal l; simp [encodeRle]; omega
  | lastEol l => have := line_minimal l; simp [encodeRle]; omega
  | @cons b row rows rest l ne _ ih =>
    have := line_minimal l
    cases rows with
    | nil => exact absurd rfl ne
    | cons r rs => simp only [encodeRle, List.length_append, List.length_cons]; omega

/-! ## 読む -/

theorem dec_run (f : Nat) (n v : UInt8) (rest cur : List UInt8) (h : n ≠ 0) :
    decodeRle (f + 1) (n :: v :: rest) cur = decodeRle f rest (cur ++ List.replicate n.toNat v) := by
  rw [decodeRle] <;> intros <;> simp_all

theorem dec_abs (f : Nat) (n : UInt8) (rest cur : List UInt8) (h0 : n ≠ 0) (h1 : n ≠ 1) :
    decodeRle (f + 1) (0 :: n :: rest) cur =
      if 3 ≤ n.toNat ∧ n.toNat + n.toNat % 2 ≤ rest.length then
        decodeRle f (rest.drop (n.toNat + n.toNat % 2)) (cur ++ rest.take n.toNat)
      else none := by
  rw [decodeRle] <;> intros <;> simp_all

/-- 1 行ぶんを読むと、いまの行に足される -/
theorem decode_line {bytes row : List UInt8} (h : Line bytes row) (tail cur : List UInt8) (f : Nat)
    (hf : (bytes ++ tail).length ≤ f) :
    ∃ g, tail.length ≤ g ∧ decodeRle f (bytes ++ tail) cur = decodeRle g tail (cur ++ row) := by
  induction h generalizing cur f with
  | nil => exact ⟨f, hf, by simp⟩
  | @cons b p more rest item _ ih =>
    cases item with
    | @run n v h1 h2 =>
      have hn : n.toUInt8.toNat = n := by
        rw [show n.toUInt8 = UInt8.ofNat n from rfl, UInt8.toNat_ofNat']; omega
      have h0 : n.toUInt8 ≠ 0 := fun e => by
        have := congrArg UInt8.toNat e; rw [hn] at this; simp at this; omega
      simp only [List.cons_append, List.nil_append, List.length_cons] at hf ⊢
      cases f with
      | zero => omega
      | succ f =>
        obtain ⟨g, hg, e⟩ := ih (cur ++ List.replicate n v) f (by omega)
        refine ⟨g, hg, ?_⟩
        rw [List.append_assoc] at e
        rwa [dec_run _ _ _ _ _ h0, hn]
    | @absolute _ pad h3 h255 hp =>
      have hn : p.length.toUInt8.toNat = p.length := by
        rw [show p.length.toUInt8 = UInt8.ofNat p.length from rfl, UInt8.toNat_ofNat']; omega
      have h0 : p.length.toUInt8 ≠ 0 := fun e => by
        have := congrArg UInt8.toNat e; rw [hn] at this; simp at this; simp [this] at h3
      have h1' : p.length.toUInt8 ≠ 1 := fun e => by
        have := congrArg UInt8.toNat e; rw [hn] at this; simp at this; omega
      simp only [List.cons_append, List.append_assoc, List.length_cons] at hf ⊢
      cases f with
      | zero => omega
      | succ f =>
        have hlen : (p ++ pad).length = p.length + p.length % 2 := by simp [hp]
        have d : (p ++ (pad ++ (more ++ tail))).drop (p.length + p.length % 2) = more ++ tail := by
          rw [← List.append_assoc, ← hlen, List.drop_left]
        have le : p.length + p.length % 2 ≤ (p ++ (pad ++ (more ++ tail))).length := by
          simp [hp]
        obtain ⟨g, hg, e⟩ := ih (cur ++ p) f (by
          simp only [List.length_append] at hf ⊢; omega)
        refine ⟨g, hg, ?_⟩
        have one : decodeRle (f + 1) (0 :: p.length.toUInt8 :: (p ++ (pad ++ (more ++ tail)))) cur =
            decodeRle f (more ++ tail) (cur ++ p) := by
          rw [dec_abs _ _ _ _ h0 h1', hn, ite_eq_left ⟨h3, le⟩, d,
            List.take_left' rfl]
        rw [one, e, List.append_assoc]

/-- 仕様を満たすどの列も、読むと元の行になる -/
theorem rle_decode {rows bytes} (h : Rle8 rows bytes) (ne : ∀ row ∈ rows, row ≠ []) (f : Nat)
    (hf : bytes.length < f) : decodeRle f bytes [] = some rows := by
  induction h generalizing f with
  | @last b row l =>
    obtain ⟨g, hg, e⟩ := decode_line l [0, 1] [] f (by omega)
    rw [e]
    cases g with
    | zero => simp at hg
    | succ g => simp [decodeRle]
  | @lastEol b row l =>
    obtain ⟨g, hg, e⟩ := decode_line l [0, 0, 0, 1] [] f (by omega)
    rw [e]
    cases g with
    | zero => simp at hg
    | succ g => simp [decodeRle]
  | @cons b row rows rest l nil r ih =>
    obtain ⟨g, hg, e⟩ := decode_line l (0 :: 0 :: rest) [] f (by omega)
    rw [e]
    have len : (b ++ 0 :: 0 :: rest).length = b.length + rest.length + 2 := by simp; omega
    cases g with
    | zero => simp at hg
    | succ g =>
      have ne' : ∀ row ∈ rows, row ≠ [] := fun x hx => ne x (by simp [hx])
      have h01 : rest ≠ [0, 1] := fun e' => by
        have := ih ne' 3 (by simp [e'])
        rw [e'] at this
        simp [decodeRle] at this
        exact ne' [] (by rw [← this]; simp) rfl
      rw [decodeRle, ite_eq_right h01, ih ne' g (by simp at hg; omega)]
      rfl

/-! ## ファイル全体 -/

theorem stride_ge (w : Nat) : w ≤ stride w := by unfold stride; omega

theorem raw_decode (w : Nat) (rows : List (List UInt8)) (h : ∀ row ∈ rows, row.length = w) :
    decodeRaw w rows.length (encodeRaw w rows) = some rows := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    have hr := h row (by simp)
    have le := stride_ge w
    have len : (row ++ List.replicate (stride w - w) (0 : UInt8)).length = stride w := by
      simp [hr]; omega
    have e : encodeRaw w (row :: rows) =
        (row ++ List.replicate (stride w - w) 0) ++ encodeRaw w rows := by
      simp [encodeRaw]
    rw [List.length_cons, decodeRaw, e, ite_eq_left (by rw [List.length_append, len]; omega),
      List.drop_left' len, ih (fun r hr => h r (by simp [hr]))]
    rw [List.append_assoc, List.take_left' hr]
    rfl

theorem palette_read (p : List Color) (tail : List UInt8) :
    readPalette p.length (paletteBytes p ++ tail) = p := by
  induction p with
  | nil => rfl
  | cons c p ih => simpa [paletteBytes, readPalette] using ih

theorem palette_length (p : List Color) : (paletteBytes p).length = 4 * p.length := by
  induction p with
  | nil => rfl
  | cons c p ih => simp [paletteBytes] at ih ⊢; omega

theorem le32_value (n : Nat) (h : n < 2 ^ 32) :
    n.toUInt8.toNat + 256 * (n / 256).toUInt8.toNat + 65536 * (n / 65536).toUInt8.toNat +
      16777216 * (n / 16777216).toUInt8.toNat = n := by
  have e : ∀ m : Nat, m.toUInt8.toNat = m % 256 := fun m => by
    rw [show m.toUInt8 = UInt8.ofNat m from rfl, UInt8.toNat_ofNat']
  simp only [e]
  omega

theorem line_bound (row : List UInt8) : (encodeLine row).length ≤ 2 * row.length := by
  have : ∀ row : List UInt8, ∃ bytes, Line bytes row ∧ bytes.length = 2 * row.length := by
    intro row
    induction row with
    | nil => exact ⟨[], .nil, rfl⟩
    | cons x xs ih =>
      obtain ⟨b, l, e⟩ := ih
      refine ⟨_, .cons (.run (n := 1) (v := x) (by omega) (by omega)) l, ?_⟩
      simp; omega
  obtain ⟨b, l, e⟩ := this row
  exact e ▸ line_minimal l

theorem file_decode (img : Image) (v : img.Valid) (c : Nat) (data : List UInt8)
    (hc : c = 0 ∨ c = 1) (hd : data.length < 2 ^ 31) :
    decode (file img c data) =
      (if c = 0 then decodeRaw img.width img.height data
       else decodeRle (data.length + 1) data []).map
        fun rows => ⟨img.width, img.height, img.palette, rows.reverse⟩ := by
  have hw : img.width ≤ 2 ^ 26 :=
    Nat.le_trans (Nat.le_mul_of_pos_right _ v.height_pos) v.size
  have hh : img.height ≤ 2 ^ 26 :=
    Nat.le_trans (Nat.le_mul_of_pos_left _ v.width_pos) v.size
  have hp := v.colors_le
  have field : ∀ (i n : Nat), n < 2 ^ 32 →
      (∀ j < 4, (file img c data)[i + j]? = (le32 n)[j]?) → read32 (file img c data) i = n := by
    intro i n hn g
    unfold read32 byteAt
    rw [show (file img c data)[i]? = (le32 n)[0]? from g 0 (by omega), g 1 (by omega),
      g 2 (by omega), g 3 (by omega)]
    exact le32_value n hn
  have get : ∀ (k i : Nat), (file img c data)[k + i]? = ((file img c data).drop k)[i]? :=
    fun k i => (List.getElem?_drop ..).symm
  have at4 : ∀ (i n : Nat), n < 2 ^ 32 →
      (∃ tail, (file img c data).drop i = le32 n ++ tail) → read32 (file img c data) i = n := by
    intro i n hn ⟨tail, e⟩
    refine field i n hn fun j hj => ?_
    rw [get, e, List.getElem?_append_left (by simpa [le32] using hj)]
  have off : read32 (file img c data) 10 = 54 + 4 * img.palette.length :=
    at4 _ _ (by omega) (by simp [file, le32, le16])
  have ew : read32 (file img c data) 18 = img.width :=
    at4 _ _ (by omega) (by simp [file, le32, le16])
  have eh : read32 (file img c data) 22 = img.height :=
    at4 _ _ (by omega) (by simp [file, le32, le16])
  have ec : read32 (file img c data) 30 = c :=
    at4 _ _ (by omega) (by simp [file, le32, le16])
  have en : read32 (file img c data) 46 = img.palette.length :=
    at4 _ _ (by omega) (by simp [file, le32, le16])
  have e14 : read32 (file img c data) 14 = 40 :=
    at4 _ _ (by omega) (by simp [file, le32, le16])
  have magic : (file img c data).take 2 = [0x42, 0x4d] ∧ read32 (file img c data) 14 = 40 ∧
      byteAt (file img c data) 28 = 8 ∧ byteAt (file img c data) 29 = 0 :=
    ⟨by simp [file], e14, by simp [byteAt, file, le32, le16],
      by simp [byteAt, file, le32, le16]⟩
  have pal : (file img c data).drop 54 = paletteBytes img.palette ++ data := by
    simp [file, le32, le16]
  have dat : (file img c data).drop (54 + 4 * img.palette.length) = data := by
    rw [← List.drop_drop, pal, List.drop_left' (palette_length _)]
  unfold decode
  simp only [off, ew, eh, ec, en, ite_eq_left magic, pal, dat, palette_read]
  rcases hc with rfl | rfl <;> simp

theorem raw_length (w : Nat) (rows : List (List UInt8)) (h : ∀ row ∈ rows, row.length = w) :
    (encodeRaw w rows).length = rows.length * stride w := by
  induction rows with
  | nil => simp [encodeRaw]
  | cons row rows ih =>
    have hr := h row (by simp)
    have le := stride_ge w
    have := ih (fun r hr => h r (by simp [hr]))
    simp only [encodeRaw, List.flatMap_cons, List.length_append, List.length_replicate,
      List.length_cons, Nat.succ_mul] at this ⊢
    omega

/-- 条件を満たす画像は、書いて読むと元に戻る -/
theorem decode_encode (img : Image) (v : img.Valid) : decode (encode img) = some img := by
  have rw' : ∀ row ∈ img.rows.reverse, row.length = img.width :=
    fun row h => v.width_eq row (List.mem_reverse.mp h)
  have rl : img.rows.reverse.length = img.height := by rw [List.length_reverse, v.height_eq]
  have ne : img.rows.reverse ≠ [] := fun e => by
    have := congrArg List.length e
    rw [rl] at this; simp at this
    have := v.height_pos; omega
  have hraw : (encodeRaw img.width img.rows.reverse).length < 2 ^ 31 := by
    rw [raw_length _ _ rw', rl]
    have s : stride img.width ≤ img.width + 3 := by unfold stride; omega
    have h1 := Nat.mul_le_mul_left img.height s
    have h2 : img.height ≤ img.width * img.height := Nat.le_mul_of_pos_left _ v.width_pos
    have h3 := v.size
    rw [Nat.mul_add, Nat.mul_comm img.height img.width] at h1
    omega
  unfold encode
  dsimp only
  split
  · next shorter =>
    rw [file_decode img v 1 _ (.inr rfl) (by omega), ite_eq_right (by omega),
      rle_decode (rle_correct _ ne) (fun row h e => by
        have := rw' row h; rw [e] at this; have := v.width_pos; simp at *; omega)
        _ (Nat.lt_succ_self _)]
    simp
  · rw [file_decode img v 0 _ (.inl rfl) hraw, ite_eq_left rfl, ← rl, raw_decode _ _ rw']
    simp [rl]

/-- 選んだデータは、無圧縮にも、仕様を満たすどの RLE8 の列にも、負けない -/
theorem encode_shortest (img : Image) (v : img.Valid) (bytes : List UInt8)
    (h : Rle8 img.rows.reverse bytes) :
    (encode img).length ≤ (file img 0 (encodeRaw img.width img.rows.reverse)).length ∧
      (encode img).length ≤ (file img 1 bytes).length := by
  have := rle_minimal h
  have len : ∀ c d, (file img c d).length = 54 + 4 * img.palette.length + d.length := by
    intro c d
    simp [file, le32, le16, palette_length]; omega
  unfold encode
  dsimp only
  split <;> simp only [len] <;> omega

end Hlang.Bmp
