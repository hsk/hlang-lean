import Hlang.Gif
import Hlang.LzwProofs

/-!
GIF ファイル全体の往復の証明。

`decode_encode`: 色数が色表に収まる（劣化しない）アニメーションは、必ず書き出せて、
読み直すと元に戻る。
-/

namespace Hlang.Gif

open Hlang.Lzw

/-! ## 繰り返し -/

theorem iter_induct {α} (f : α → Nat → α) (n : Nat) (P : Nat → α → Prop)
    (step : ∀ i a, i < n → P i a → P (i + 1) (f a i)) (i : Nat) (a : α) (hi : i ≤ n)
    (h : P i a) : P n (iter f n i a) := by
  induction hk : n - i generalizing i a with
  | zero =>
    have : i = n := by omega
    subst this
    rw [iter, ite_eq_right (Nat.lt_irrefl _)]; exact h
  | succ k ih =>
    have hlt : i < n := by omega
    rw [iter, ite_eq_left hlt]
    exact ih (i + 1) _ hlt (step i a hlt h) (by omega)

/-! ## 読み込みの合成 -/

/-- `l` が次に並んでいれば、`m` はそれを読み切って `a` を返す -/
def Reads {α} (m : M α) (l : List UInt8) (a : α) : Prop :=
  ∀ (data : ByteArray) (pos : Nat), l <+: data.data.toList.drop pos →
    m ⟨data, pos⟩ = .ok (a, ⟨data, pos + l.length⟩)

theorem reads_pure {α} (a : α) : Reads (pure a : M α) [] a := fun _ _ _ => rfl

theorem reads_bind {α β} {m : M α} {f : α → M β} {l l' : List UInt8} {a : α} {b : β}
    (h : Reads m l a) (h' : Reads (f a) l' b) : Reads (m >>= f) (l ++ l') b := by
  intro data pos hp
  have h1 : l <+: data.data.toList.drop pos := (List.prefix_append _ _).trans hp
  have h2 : l' <+: data.data.toList.drop (pos + l.length) := by
    rw [← List.drop_drop]; exact prefix_drop hp
  show Except.bind (m ⟨data, pos⟩) (fun x => f x.1 x.2) = _
  rw [h data pos h1]
  show f a ⟨data, pos + l.length⟩ = _
  rw [h' data _ h2, List.length_append, Nat.add_assoc]

theorem reads_cons {β} {f : UInt8 → M β} {x : UInt8} {l : List UInt8} {b : β}
    {m : M UInt8} (h : Reads m [x] x) (h' : Reads (f x) l b) : Reads (m >>= f) (x :: l) b :=
  reads_bind h h'

theorem byte_spec (data : ByteArray) (pos : Nat) (x : UInt8) (t : List UInt8)
    (h : x :: t = data.data.toList.drop pos) :
    pos < data.size ∧ data[pos]! = x := by
  have hget : data.data.toList[pos]? = some x := by
    have := congrArg (·[0]?) h
    simpa [List.getElem?_drop] using this.symm
  rw [Array.getElem?_toList] at hget
  obtain ⟨hlt, he⟩ := Array.getElem?_eq_some_iff.mp hget
  refine ⟨hlt, ?_⟩
  rw [getElem!_pos data pos hlt]
  exact he

theorem reads_byte (x : UInt8) : Reads byte [x] x.toNat := by
  intro data pos ⟨t, ht⟩
  obtain ⟨hlt, he⟩ := byte_spec data pos x t ht
  have : ¬ pos ≥ data.size := by omega
  simp [byte, bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, set,
    StateT.set, pure, StateT.pure, Except.pure, this, he]

theorem reads_take (l : List UInt8) (n : Nat) (hn : l.length = n) (hne : l ≠ []) :
    Reads (take n) l ⟨l.toArray⟩ := by
  intro data pos hp
  subst hn
  have hlen : pos + l.length ≤ data.size := by
    have := hp.length_le
    simp at this
    cases l with
    | nil => exact absurd rfl hne
    | cons => show _ ≤ data.data.size; simp at this ⊢; omega
  have hex : data.extract pos (pos + l.length) = ⟨l.toArray⟩ := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]
    simp only [Nat.add_sub_cancel_left]
    exact (List.prefix_iff_eq_take.mp hp).symm
  have : ¬ pos + l.length > data.size := by omega
  simp [take, bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, set,
    StateT.set, pure, StateT.pure, Except.pure, this, hex]

theorem reads_word (v : Nat) (hv : v < 65536) :
    Reads word [v.toUInt8, (v >>> 8).toUInt8] v := by
  have e : v.toUInt8.toNat + 256 * (v >>> 8).toUInt8.toNat = v := by
    rw [Nat.toUInt8_eq, Nat.toUInt8_eq, UInt8.toNat_ofNat', UInt8.toNat_ofNat',
      Nat.shiftRight_eq_div_pow]
    omega
  have h := reads_bind (reads_byte v.toUInt8)
    (f := fun lo => do let hi ← byte; pure (lo + 256 * hi))
    (reads_bind (reads_byte (v >>> 8).toUInt8) (reads_pure _))
  rw [e] at h
  exact h

/-! ## サブブロック -/

theorem data_push (a : ByteArray) (b : UInt8) : (a.push b).data.toList = a.data.toList ++ [b] := by
  simp [ByteArray.push]

theorem data_app (a b : ByteArray) : (a.append b).data.toList = a.data.toList ++ b.data.toList := by
  show (a ++ b).data.toList = _
  simp

theorem chunks_spec (data : ByteArray) (p : Nat) (out : ByteArray) :
    ∃ B : List UInt8, (chunks data p out).data.toList = out.data.toList ++ B ∧
      ∀ fuel acc, B.length ≤ fuel →
        Reads (subBlocksGo fuel acc) B (acc ++ data.extract p data.size) := by
  induction h : data.size - p using Nat.strongRecOn generalizing p out with
  | ind k ih =>
    by_cases hp : p < data.size
    · let n := min 255 (data.size - p)
      have hn : 0 < n ∧ n ≤ 255 ∧ p + n ≤ data.size := by simp only [n]; omega
      obtain ⟨B, hB, hr⟩ := ih (data.size - (p + n)) (by omega) (p + n)
        ((out.push n.toUInt8).append (data.extract p (p + n))) rfl
      let piece := (data.extract p (p + n)).data.toList
      have hpl : piece.length = n := by
        show (data.extract p (p + n)).size = n
        rw [ByteArray.size_extract]; omega
      refine ⟨n.toUInt8 :: (piece ++ B), ?_, ?_⟩
      · rw [chunks, ite_eq_left hp]
        show (chunks data (p + n) _).data.toList = _
        rw [hB, data_app, data_push]
        simp [piece]
      · intro fuel acc hf
        obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
        have hbyte : n.toUInt8.toNat = n := by
          rw [Nat.toUInt8_eq, UInt8.toNat_ofNat']; omega
        have h1 := reads_byte n.toUInt8
        rw [hbyte] at h1
        refine reads_bind (l := [n.toUInt8]) h1 ?_
        have hn0 : ¬ (n == 0) = true := by simp; omega
        rw [ite_eq_right hn0]
        refine reads_bind (reads_take piece n hpl (by
          intro h0; rw [h0] at hpl; simp at hpl; omega)) ?_
        have := hr f (acc.append ⟨piece.toArray⟩) (by simp at hf; omega)
        have he : acc.append ⟨piece.toArray⟩ ++ data.extract (p + n) data.size
            = acc ++ data.extract p data.size := by
          have e1 : acc.append ⟨piece.toArray⟩ = acc ++ data.extract p (p + n) := by
            show acc ++ ⟨(data.extract p (p + n)).data.toList.toArray⟩ = _
            rw [Array.toArray_toList]
          rw [e1, ByteArray.append_assoc, ByteArray.extract_append_extract,
            Nat.min_eq_left (by omega), Nat.max_eq_right (by omega)]
        rw [he] at this
        exact this
    · refine ⟨[0], by rw [chunks, ite_eq_right hp, data_push], ?_⟩
      intro fuel acc hf
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
      have he : acc ++ data.extract p data.size = acc := by
        have : data.extract p data.size = .empty := by
          apply ByteArray.size_eq_zero_iff.mp
          rw [ByteArray.size_extract]; omega
        rw [this]; simp
      rw [he]
      exact reads_bind (l := [0]) (l' := []) (reads_byte 0) (reads_pure acc)

theorem reads_subBlocks {B : List UInt8} {a : ByteArray}
    (h : ∀ fuel, B.length ≤ fuel → Reads (subBlocksGo fuel .empty) B a) : Reads subBlocks B a := by
  intro data pos hp
  have : B.length ≤ data.size + 1 := by
    have := hp.length_le
    rw [List.length_drop] at this
    have e : data.data.toList.length = data.size := rfl
    omega
  show subBlocksGo (data.size + 1) .empty ⟨data, pos⟩ = _
  exact h _ this data pos hp

/-! ## 画素の描画 -/

theorem bget (a : ByteArray) (j : Nat) : a[j]! = a.data[j]! := by
  by_cases h : j < a.size
  · rw [getElem!_pos a j h, getElem!_pos a.data j h]; rfl
  · rw [getElem!_neg a j h, getElem!_neg a.data j h]

theorem bsize_set (a : ByteArray) (i : Nat) (v : UInt8) : (a.set! i v).size = a.size := by
  show (a.data.set! i v).size = a.data.size
  simp

theorem bget_set (a : ByteArray) (i j : Nat) (v : UInt8) (hi : i < a.size) :
    (a.set! i v)[j]! = if i = j then v else a[j]! := by
  rw [bget, bget]
  exact getElem!_set! a.data i j v hi

/-- 4 バイトを続けて書く -/
theorem set4 (c : ByteArray) (at_ : Nat) (v0 v1 v2 v3 : UInt8) (h : at_ + 4 ≤ c.size) :
    let d := (((c.set! at_ v0).set! (at_ + 1) v1).set! (at_ + 2) v2).set! (at_ + 3) v3
    d.size = c.size ∧ ∀ j, d[j]! = if j = at_ then v0 else if j = at_ + 1 then v1
      else if j = at_ + 2 then v2 else if j = at_ + 3 then v3 else c[j]! := by
  intro d
  refine ⟨by simp [d, bsize_set], fun j => ?_⟩
  show (((c.set! at_ v0).set! (at_ + 1) v1).set! (at_ + 2) v2 |>.set! (at_ + 3) v3)[j]! = _
  rw [bget_set _ _ _ _ (by simp [bsize_set]; omega), bget_set _ _ _ _ (by simp [bsize_set]; omega),
    bget_set _ _ _ _ (by simp [bsize_set]; omega), bget_set _ _ _ _ (by omega)]
  repeat' split
  all_goals first | rfl | omega

theorem pos_inj {width x y x' y' : Nat} (hx : x < width) (hx' : x' < width)
    (h : y * width + x = y' * width + x') : x = x' ∧ y = y' := by
  have hw : 0 < width := by omega
  have m : ∀ a b, b < width → (a * width + b) % width = b := fun a b hb => by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
  have q : ∀ a b, b < width → (a * width + b) / width = a := fun a b hb => by
    rw [Nat.mul_comm, Nat.mul_add_div hw, Nat.div_eq_of_lt hb]; rfl
  have h1 := congrArg (· % width) h
  have h2 := congrArg (· / width) h
  simp only [m _ _ hx, m _ _ hx'] at h1
  simp only [q _ _ hx, q _ _ hx'] at h2
  exact ⟨h1, h2⟩

theorem pos_lt {width height x y : Nat} (hx : x < width) (hy : y < height) :
    y * width + x < width * height := by
  have h : (y + 1) * width ≤ height * width := Nat.mul_le_mul_right _ hy
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm height] at h
  omega

/-- 矩形の中の `(x, y)` が、何番目の画素か -/
theorem local_index {w x y i : Nat} (hx : x < w) : y * w + x = i ↔ x = i % w ∧ y = i / w := by
  have hw : 0 < w := by omega
  constructor
  · intro h
    subst h
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx, Nat.mul_add_div hw,
      Nat.div_eq_of_lt hx]
    exact ⟨rfl, by omega⟩
  · rintro ⟨rfl, rfl⟩
    rw [Nat.mul_comm]; exact Nat.div_add_mod i w

/-- 画素 `i` が書く値 -/
def pixelByte (p : Picture) (i k : Nat) : UInt8 :=
  if k < 3 then p.palette[3 * p.pixels[i]!.toNat + k]! else 255

/-- 矩形の左上から数えて `n` 画素目までを描いた画面 -/
def Drawn (p : Picture) (canvas : ByteArray) (n : Nat) (c : ByteArray) : Prop :=
  c.size = canvas.size ∧ ∀ x y k, x < p.width → y < p.height → k < 4 →
    c[(y * p.width + x) * 4 + k]! =
      if p.left ≤ x ∧ x < p.left + p.w ∧ p.top ≤ y ∧ (y - p.top) * p.w + (x - p.left) < n ∧
          p.transparent ≠ some p.pixels[(y - p.top) * p.w + (x - p.left)]!.toNat
      then pixelByte p ((y - p.top) * p.w + (x - p.left)) k
      else canvas[(y * p.width + x) * 4 + k]!

theorem draw_spec (p : Picture) (canvas : ByteArray) (hr : p.rows = #[])
    (hx : p.left + p.w ≤ p.width) (hy : p.top + p.h ≤ p.height)
    (hc : canvas.size = p.width * p.height * 4)
    (hp : ∀ i, i < p.w * p.h → p.transparent ≠ some p.pixels[i]!.toNat →
      3 * p.pixels[i]!.toNat + 2 < p.palette.size) :
    ∃ c, draw p canvas = .ok c ∧ Drawn p canvas (p.w * p.h) c := by
  unfold draw
  refine iter_induct _ _ (fun n (r : Except String ByteArray) => ∃ c, r = Except.ok c ∧ Drawn p canvas n c)
    ?_ 0 _ (Nat.zero_le _) ?_
  · rintro i r hi ⟨c, rfl, hsz, hd⟩
    show ∃ c', drawPixel p i c = .ok c' ∧ Drawn p canvas (i + 1) c'
    have hw : 0 < p.w := by
      cases h : p.w with
      | zero => simp [h] at hi
      | succ => omega
    have hxi : i % p.w < p.w := Nat.mod_lt _ hw
    have hyi : i / p.w < p.h := Nat.div_lt_of_lt_mul hi
    have hX : p.left + i % p.w < p.width := by omega
    have hY : p.top + i / p.w < p.height := by omega
    have hrows : p.rows.isEmpty = true := by rw [hr]; rfl
    -- いま書く画素かどうか
    have key : ∀ x y, p.left ≤ x → x < p.left + p.w → p.top ≤ y →
        ((y - p.top) * p.w + (x - p.left) = i ↔ x = p.left + i % p.w ∧ y = p.top + i / p.w) := by
      intro x y h1 h2 h3
      rw [local_index (by omega)]
      omega
    by_cases ht : p.transparent = some p.pixels[i]!.toNat
    · refine ⟨c, ?_, hsz, fun x y k h1 h2 h3 => ?_⟩
      · simp [drawPixel, ht]
      · rw [hd x y k h1 h2 h3]
        by_cases he : p.left ≤ x ∧ x < p.left + p.w ∧ p.top ≤ y ∧
            (y - p.top) * p.w + (x - p.left) = i
        · obtain ⟨a, b, d, e⟩ := he
          rw [ite_eq_right (by rw [e]; simp [ht]), ite_eq_right (by rw [e]; simp [ht])]
        · congr 1
          apply propext
          constructor
          · rintro ⟨a, b, d, e, f⟩; exact ⟨a, b, d, by omega, f⟩
          · rintro ⟨a, b, d, e, f⟩
            exact ⟨a, b, d, by
              have : (y - p.top) * p.w + (x - p.left) ≠ i := fun h => he ⟨a, b, d, h⟩
              omega, f⟩
    · have hpal := hp i hi ht
      have hat : (((p.top + i / p.w) * p.width + p.left + i % p.w) * 4) + 4 ≤ c.size := by
        have := pos_lt hX hY
        rw [hsz, hc, Nat.add_assoc]; omega
      obtain ⟨s1, s2⟩ := set4 c _ p.palette[3 * p.pixels[i]!.toNat]!
        p.palette[3 * p.pixels[i]!.toNat + 1]! p.palette[3 * p.pixels[i]!.toNat + 2]! 255 hat
      refine ⟨_, ?_, s1.trans hsz, fun x y k h1 h2 h3 => ?_⟩
      · have c1 : (p.transparent != some p.pixels[i]!.toNat) = true := by simpa using ht
        have c2 : ¬ (3 * p.pixels[i]!.toNat + 2 ≥ p.palette.size) := by omega
        unfold drawPixel
        simp only [hrows, ite_true, c1, hX, hY, decide_true, Bool.and_true, ite_eq_right c2]
      · rw [s2, hd x y k h1 h2 h3]
        by_cases he : x = p.left + i % p.w ∧ y = p.top + i / p.w
        · obtain ⟨rfl, rfl⟩ := he
          have e : (p.top + i / p.w - p.top) * p.w + (p.left + i % p.w - p.left) = i :=
            (key (p.left + i % p.w) (p.top + i / p.w) (Nat.le_add_right _ _)
              (Nat.add_lt_add_left hxi _) (Nat.le_add_right _ _)).mpr ⟨rfl, rfl⟩
          rw [e]
          have cnew : p.left ≤ p.left + i % p.w ∧ p.left + i % p.w < p.left + p.w ∧
              p.top ≤ p.top + i / p.w ∧ i < i + 1 ∧ p.transparent ≠ some p.pixels[i]!.toNat :=
            ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hxi _, Nat.le_add_right _ _, Nat.lt_succ_self _, ht⟩
          rw [ite_eq_left cnew]
          have ea : ((p.top + i / p.w) * p.width + (p.left + i % p.w)) * 4
              = ((p.top + i / p.w) * p.width + p.left + i % p.w) * 4 := by rw [Nat.add_assoc]
          rw [ea]
          match k, h3 with
          | 0, _ => rw [ite_eq_left (by omega)]; rfl
          | 1, _ => rw [ite_eq_right (by omega), ite_eq_left rfl]; rfl
          | 2, _ => rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]; rfl
          | 3, _ =>
            rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_left rfl]; rfl
        · have hne : y * p.width + x ≠ (p.top + i / p.w) * p.width + p.left + i % p.w := by
            intro h
            rw [Nat.add_assoc] at h
            exact he (pos_inj h1 hX h)
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega)]
          congr 1
          apply propext
          constructor
          · rintro ⟨a, b, d, e, f⟩; exact ⟨a, b, d, by omega, f⟩
          · rintro ⟨a, b, d, e, f⟩
            have : (y - p.top) * p.w + (x - p.left) ≠ i := fun h => he ((key x y a b d).mp h)
            exact ⟨a, b, d, by omega, f⟩
  · exact ⟨canvas, rfl, rfl, fun x y k _ _ _ => by rw [ite_eq_right (by omega)]⟩

/-! ## 色表を作る -/

theorem nodup_length_le {α} [BEq α] [LawfulBEq α] (l m : List α) (h : l.Nodup)
    (hs : ∀ x ∈ l, x ∈ m) : l.length ≤ m.length := by
  induction l generalizing m with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp h
    have ham : a ∈ m := hs a (by simp)
    have := ih (m.erase a) hl (fun x hx => by
      have hxa : x ≠ a := fun e => ha (e ▸ hx)
      exact (List.mem_erase_of_ne hxa).mpr (hs x (by simp [hx])))
    rw [List.length_erase_of_mem ham] at this
    have := List.length_pos_of_mem ham
    simp; omega

theorem countColors_spec (n : Nat) (col : Nat → Option Nat) :
    (∀ c k, (countColors n col)[c]? = some k → 0 < k ∧ ∃ j, j < n ∧ col j = some c) ∧
    (∀ j c, j < n → col j = some c → c ∈ countColors n col) := by
  unfold countColors
  refine iter_induct _ _ (fun i (m : Std.HashMap Nat Nat) =>
    (∀ c k, m[c]? = some k → 0 < k ∧ ∃ j, j < i ∧ col j = some c) ∧
    (∀ j c, j < i → col j = some c → c ∈ m)) ?_ 0 _ (Nat.zero_le _) ⟨by simp, by omega⟩
  intro i m hi ⟨h1, h2⟩
  cases hc : col i with
  | none =>
    refine ⟨fun c k h => ?_, fun j c hj h => ?_⟩
    · obtain ⟨a, j, hj, e⟩ := h1 c k h
      exact ⟨a, j, by omega, e⟩
    · by_cases e : j = i
      · subst e; rw [hc] at h; cases h
      · exact h2 j c (by omega) h
  | some d =>
    refine ⟨fun c k h => ?_, fun j c hj h => ?_⟩
    · simp only at h
      rw [Std.HashMap.getElem?_insert] at h
      split at h
      · rename_i e
        have e : d = c := by simpa using e
        injection h with h
        exact ⟨by omega, i, by omega, by rw [hc, e]⟩
      · obtain ⟨a, j, hj, e⟩ := h1 c k h
        exact ⟨a, j, by omega, e⟩
    · simp only
      rw [Std.HashMap.mem_insert]
      by_cases e : j = i
      · subst e; rw [hc] at h; injection h with h; exact .inl (by simp [h])
      · exact .inr (h2 j c (by omega) h)

theorem anyClear_false (n : Nat) (col : Nat → Option Nat) (h : ∀ j, j < n → col j ≠ none) :
    anyClear n col = false := by
  unfold anyClear
  refine iter_induct _ _ (fun _ b => b = false) ?_ 0 _ (Nat.zero_le _) rfl
  intro i b hi hb
  have := h i hi
  cases hc : col i with
  | none => exact absurd hc this
  | some => simp [hb]

theorem anyClear_true (n : Nat) (col : Nat → Option Nat) (j : Nat) (hj : j < n)
    (h : col j = none) : anyClear n col = true := by
  unfold anyClear
  have := iter_induct (fun b i => b || (col i).isNone) n (fun i b => j < i → b = true)
    (fun i b _ ih hlt => by
      by_cases e : j = i
      · subst e; simp [h]
      · simp [ih (by omega)]) 0 false (Nat.zero_le _) (by omega)
  exact this hj

theorem push_get (a : ByteArray) (v : UInt8) (m : Nat) :
    (a.push v)[m]! = if m = a.size then v else a[m]! := by
  have e : a.data.size = a.size := rfl
  rw [bget, bget, ByteArray.data_push]
  simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_push, e]
  split <;> rfl

theorem paletteOf_spec (boxes : Array (Array Count)) :
    (paletteOf boxes).size = 3 * boxes.size ∧ ∀ j k, j < boxes.size → k < 3 →
      (paletteOf boxes)[3 * j + k]! = average boxes[j]! k := by
  unfold paletteOf
  refine iter_induct _ _ (fun i (p : ByteArray) => p.size = 3 * i ∧ ∀ j k, j < i → k < 3 →
    p[3 * j + k]! = average boxes[j]! k) ?_ 0 _ (Nat.zero_le _) ⟨rfl, by omega⟩
  intro i p hi ⟨hs, hv⟩
  refine ⟨by simp [ByteArray.size_push]; omega, fun j k hj hk => ?_⟩
  have s1 : (p.push (average boxes[i]! 0)).size = 3 * i + 1 := by rw [ByteArray.size_push, hs]
  have s2 : ((p.push (average boxes[i]! 0)).push (average boxes[i]! 1)).size = 3 * i + 2 := by
    rw [ByteArray.size_push, s1]
  rw [push_get, push_get, push_get, s1, s2, hs]
  by_cases e : j = i
  · subst e
    match k, hk with
    | 0, _ => rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    | 1, _ => rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    | 2, _ => rw [ite_eq_left (by omega)]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    exact hv j k (by omega) hk

theorem average_single (c n k : Nat) (h : 0 < n) :
    average #[(c, n)] k = (channel c k).toUInt8 := by
  have e : (channel c k * n + n / 2) / n = channel c k := by
    rw [Nat.mul_comm, Nat.mul_add_div h, Nat.div_eq_of_lt (by omega)]; rfl
  simp [average, e]

theorem tableOf_spec (L : List Count) (hn : (L.map (·.1)).Nodup) :
    ∀ j, (hj : j < L.length) → (tableOf (L.toArray.map (#[·]))).getD L[j].1 0 = j := by
  unfold tableOf
  have hsize : (L.toArray.map (#[·])).size = L.length := by simp
  rw [hsize]
  refine iter_induct _ _ (fun i (t : Std.HashMap Nat Nat) =>
    ∀ j, (hj : j < L.length) → j < i → t.getD L[j].1 0 = j) ?_ 0 _ (Nat.zero_le _) (by omega)
    |> fun h j hj => h j hj hj
  intro i t hi ih j hj hji
  have hbox : (L.toArray.map (#[·]))[i]! = #[L[i]] := by
    rw [getElem!_pos _ i (by simpa using hi)]; simp
  simp only [hbox]
  show (#[L[i]].foldl (fun t x => t.insert x.1 i) t).getD L[j].1 0 = j
  have : #[L[i]].foldl (fun t x => t.insert x.1 i) t = t.insert L[i].1 i := by simp
  rw [this, Std.HashMap.getD_insert]
  by_cases e : j = i
  · subst e; simp
  · have hne : L[i].1 ≠ L[j].1 := by
      intro h
      have := (List.getElem_inj (xs := L.map (·.1)) (i := i) (j := j)
        (h₀ := by simpa using hi) (h₁ := by simpa using hj) hn).mp (by simpa using h)
      exact e this.symm
    rw [ite_eq_right (by simpa using hne)]
    exact ih j hj (by omega)

theorem indices_spec (n : Nat) (col : Nat → Option Nat) (table : Std.HashMap Nat Nat) (ci : Nat) :
    (indices n col table ci).size = n ∧ ∀ i, i < n → (indices n col table ci)[i]! =
      (match col i with | some c => table.getD c 0 | none => ci).toUInt8 := by
  unfold indices
  refine iter_induct _ _ (fun m (p : ByteArray) => p.size = m ∧ ∀ i, i < m → p[i]! =
    (match col i with | some c => table.getD c 0 | none => ci).toUInt8) ?_ 0 _ (Nat.zero_le _)
    ⟨show (ByteArray.emptyWithCapacity n).size = 0 from rfl, by omega⟩
  intro m p _ ⟨hs, hv⟩
  refine ⟨by simp [ByteArray.size_push, hs], fun i hi => ?_⟩
  rw [push_get, hs]
  by_cases e : i = m
  · subst e; rw [ite_eq_left rfl]; rfl
  · rw [ite_eq_right e]; exact hv i (by omega)

theorem index_spec (rgba : ByteArray) (width left top w h : Nat) (reserve : Bool) (used : List Nat)
    (col : Nat → Option Nat)
    (hcol : col = fun i => color rgba width (left + i % w) (top + i / w))
    (hwh : 0 < w * h)
    (hu : used.length ≤ if reserve then 255 else 256)
    (hin : ∀ i c, i < w * h → col i = some c → c ∈ used)
    (hop : reserve = false → ∀ i, i < w * h → col i ≠ none) :
    ∃ (n : Nat) (palette pixels : ByteArray),
      index rgba width left top w h reserve = (palette, pixels, if reserve then some n else none) ∧
      palette.size = 3 * (n + reserve.toNat) ∧ 0 < n + reserve.toNat ∧ n + reserve.toNat ≤ 256 ∧
      pixels.size = w * h ∧ ∀ i, i < w * h →
        pixels[i]!.toNat < n + reserve.toNat ∧
        match col i with
        | none => reserve = true ∧ pixels[i]!.toNat = n
        | some c => pixels[i]!.toNat < n ∧
            ∀ k, k < 3 → palette[3 * pixels[i]!.toNat + k]! = (channel c k).toUInt8 := by
  have hclear : (reserve || anyClear (w * h) col) = reserve := by
    cases hr : reserve with
    | true => rfl
    | false => rw [anyClear_false _ _ (hop hr)]; rfl
  obtain ⟨c1, c2⟩ := countColors_spec (w * h) col
  let L := (countColors (w * h) col).toList.mergeSort fun a b => decide (a.1 ≤ b.1)
  have hperm : L.Perm (countColors (w * h) col).toList := List.mergeSort_perm _ _
  have hmem : ∀ x : Nat × Nat, x ∈ L ↔ (countColors (w * h) col)[x.1]? = some x.2 := by
    intro x
    rw [hperm.mem_iff, Std.HashMap.mem_toList_iff_getElem?_eq_some]
  have hnodup : (L.map (·.1)).Nodup := by
    have : ((countColors (w * h) col).toList.map (·.1)).Nodup := by
      rw [List.Nodup, List.pairwise_map]
      exact (Std.HashMap.distinct_keys_toList (m := countColors (w * h) col)).imp
        (fun h => by simpa using h)
    exact (hperm.map _).nodup_iff.mpr this
  have hlen : L.length ≤ used.length := by
    have := nodup_length_le (L.map (·.1)) used hnodup (fun c hc => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
      obtain ⟨_, j, hj, e⟩ := c1 _ _ ((hmem x).mp hx)
      exact hin j _ hj e)
    simpa using this
  have hlim : L.toArray.size ≤ if reserve then 255 else 256 := by
    simp only [List.size_toArray]; omega
  let boxes := L.toArray.map (#[·])
  have hbs : boxes.size = L.length := by simp [boxes]
  obtain ⟨p1, p2⟩ := paletteOf_spec boxes
  let pal := if reserve then (((paletteOf boxes).push 0).push 0).push 0 else paletteOf boxes
  obtain ⟨i1, i2⟩ := indices_spec (w * h) col (tableOf boxes) boxes.size
  have hn : L.length + reserve.toNat ≤ 256 := by
    cases reserve <;> simp at hu ⊢ <;> omega
  refine ⟨L.length, pal, indices (w * h) col (tableOf boxes) boxes.size, ?_, ?_, ?_, hn, i1, ?_⟩
  · unfold index
    simp only [← hcol, hclear]
    change (_, _, _) = _
    rw [ite_eq_left hlim]
    simp only [boxes, pal, L, List.size_toArray, Array.size_map]
  · simp only [pal]
    cases reserve <;> simp [ByteArray.size_push, p1, hbs] <;> omega
  · cases hr : reserve with
    | true => simp
    | false =>
      -- 透過色を作らないなら、少なくとも 1 色ある
      cases hc0 : col 0 with
      | none => exact absurd hc0 (hop hr 0 hwh)
      | some c =>
        have := c2 0 c hwh hc0
        rw [← Std.HashMap.mem_keys] at this
        have hk : c ∈ (countColors (w * h) col).toList.map (·.1) := by
          rwa [Std.HashMap.map_fst_toList_eq_keys]
        have := (hperm.map (·.1)).mem_iff.mpr hk
        have := List.length_pos_of_mem this
        simpa using this
  · intro i hi
    rw [i2 i hi]
    cases hc : col i with
    | none =>
      have hr : reserve = true := by
        cases hr : reserve with
        | true => rfl
        | false => exact absurd hc (hop hr i hi)
      have hlt : L.length < 256 := by simp [hr] at hn; omega
      have e : boxes.size.toUInt8.toNat = L.length := by
        rw [hbs, Nat.toUInt8_eq, UInt8.toNat_ofNat']; omega
      simp only [e]
      exact ⟨by simp [hr], hr, trivial⟩
    | some c =>
      have hck : c ∈ L.map (·.1) := by
        have := c2 i c hi hc
        rw [← Std.HashMap.mem_keys] at this
        have hk : c ∈ (countColors (w * h) col).toList.map (·.1) := by
          rwa [Std.HashMap.map_fst_toList_eq_keys]
        exact (hperm.map (·.1)).mem_iff.mpr hk
      obtain ⟨x, hx, hxc⟩ := List.mem_map.mp hck
      obtain ⟨j, hj, hxj⟩ := List.getElem_of_mem hx
      have htab : (tableOf boxes).getD c 0 = j := by
        have := tableOf_spec L hnodup j hj
        rw [hxj, hxc] at this
        exact this
      have e : ((tableOf boxes).getD c 0).toUInt8.toNat = j := by
        rw [htab, Nat.toUInt8_eq, UInt8.toNat_ofNat']; omega
      simp only [e]
      refine ⟨by omega, hj, fun k hk => ?_⟩
      have hpal : pal[3 * j + k]! = (paletteOf boxes)[3 * j + k]! := by
        have hlt : 3 * j + k < (paletteOf boxes).data.size := by
          show _ < (paletteOf boxes).size
          omega
        simp only [pal]
        split
        · have : 3 * j + k < (paletteOf boxes).size := hlt
          simp only [push_get, ByteArray.size_push]
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        · rfl
      have hbox : boxes[j]! = #[x] := by
        rw [getElem!_pos boxes j (by omega)]
        simp [boxes, hxj]
      have hpos : 0 < x.2 := (c1 _ _ ((hmem x).mp hx)).1
      rw [hpal, p2 j k (by omega) hk, hbox]
      have hxp : x = (c, x.2) := by rw [← hxc]
      rw [hxp, average_single _ _ _ hpos]

/-! ## 色の成分、ビット数 -/

theorem rgb_channels (r g b : UInt8) :
    let c := r.toNat <<< 16 ||| g.toNat <<< 8 ||| b.toNat
    (channel c 0).toUInt8 = r ∧ (channel c 1).toUInt8 = g ∧ (channel c 2).toUInt8 = b := by
  have hr := r.toNat_lt
  have hg := g.toNat_lt
  have hb := b.toNat_lt
  have e : r.toNat <<< 16 ||| g.toNat <<< 8 ||| b.toNat
      = r.toNat * 65536 + g.toNat * 256 + b.toNat := by
    rw [Nat.or_assoc, ← Nat.shiftLeft_add_eq_or_of_lt (b := b.toNat) (i := 8) (by omega),
      ← Nat.shiftLeft_add_eq_or_of_lt (i := 16) (by rw [Nat.shiftLeft_eq]; omega),
      Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    omega
  have m : ∀ x : Nat, x &&& 0xff = x % 256 := fun x => Nat.and_two_pow_sub_one_eq_mod x 8
  simp only [e, channel, m, Nat.shiftRight_eq_div_pow]
  refine ⟨?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.mp <;>
    rw [Nat.toUInt8_eq, UInt8.toNat_ofNat'] <;> omega

theorem bits_spec : ∀ n ∈ List.range 257,
    1 ≤ bitsFor n 8 1 ∧ bitsFor n 8 1 ≤ 8 ∧ n ≤ 1 <<< bitsFor n 8 1 := by decide +kernel

/-! ## 差分の矩形 -/

theorem changed_spec (a b : ByteArray) (width height : Nat) (hw : 0 < width) (hh : 0 < height) :
    ∃ l t w h, changed a b width height = (l, t, w, h) ∧ 0 < w ∧ 0 < h ∧
      l + w ≤ width ∧ t + h ≤ height ∧
      ∀ x y, x < width → y < height → ¬ (l ≤ x ∧ x < l + w ∧ t ≤ y ∧ y < t + h) →
        ∀ k, k < 3 → a[(y * width + x) * 4 + k]! = b[(y * width + x) * 4 + k]! := by
  let differ := fun q => (a[q * 4]! != b[q * 4]! || a[q * 4 + 1]! != b[q * 4 + 1]!
    || a[q * 4 + 2]! != b[q * 4 + 2]!)
  let P := fun (i : Nat) (s : Nat × Nat × Nat × Nat) =>
    s.2.2.1 ≤ width ∧ s.2.2.2 ≤ height ∧ (s.2.2.1 = 0 ∨ (s.1 < s.2.2.1 ∧ s.2.1 < s.2.2.2)) ∧
    ∀ q, q < i → differ q = true → s.1 ≤ q % width ∧ q % width < s.2.2.1 ∧
      s.2.1 ≤ q / width ∧ q / width < s.2.2.2
  have H : P (width * height) (iter (fun (x0, y0, x1, y1) p =>
      let i := p * 4
      if a[i]! != b[i]! || a[i+1]! != b[i+1]! || a[i+2]! != b[i+2]! then
        (min x0 (p % width), min y0 (p / width), max x1 (p % width + 1), max y1 (p / width + 1))
      else (x0, y0, x1, y1)) (width * height) 0 (width, height, 0, 0)) := by
    refine iter_induct _ _ P ?_ 0 _ (Nat.zero_le _)
      ⟨Nat.zero_le _, Nat.zero_le _, .inl rfl, fun q hq => by omega⟩
    rintro i ⟨x0, y0, x1, y1⟩ hi ⟨h1, h2, h3, h4⟩
    have hx : i % width < width := Nat.mod_lt _ hw
    have hy : i / width < height := Nat.div_lt_of_lt_mul hi
    simp only [P] at h1 h2 h3 h4 ⊢
    cases hd : differ i with
    | true =>
      simp only [differ] at hd
      simp only [hd, ite_true]
      refine ⟨by omega, by omega, .inr ⟨by omega, by omega⟩, fun q hq hq' => ?_⟩
      by_cases e : q = i
      · subst e; omega
      · have := h4 q (by omega) hq'; omega
    | false =>
      have hd' := hd
      simp only [differ] at hd'
      simp only [hd', Bool.false_eq_true, ite_false]
      refine ⟨h1, h2, h3, fun q hq hq' => ?_⟩
      by_cases e : q = i
      · subst e; rw [hd] at hq'; cases hq'
      · exact h4 q (by omega) hq'
  unfold changed
  revert H
  generalize iter _ (width * height) 0 (width, height, 0, 0) = s
  obtain ⟨x0, y0, x1, y1⟩ := s
  intro ⟨h1, h2, h3, h4⟩
  simp only at h1 h2 h3 h4 ⊢
  have same : ∀ x y, x < width → y < height → ¬ (x0 ≤ x ∧ x < x1 ∧ y0 ≤ y ∧ y < y1) →
      ∀ k, k < 3 → a[(y * width + x) * 4 + k]! = b[(y * width + x) * 4 + k]! := by
    intro x y hx hy hout k hk
    have hq := pos_lt hx hy
    have e := (local_index (w := width) (x := x) (y := y) (i := y * width + x) hx).mp rfl
    have hnd : differ (y * width + x) = false := by
      cases hd : differ (y * width + x) with
      | false => rfl
      | true =>
        have := h4 _ hq hd
        rw [← e.1, ← e.2] at this
        exact absurd this hout
    simp only [differ, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hnd
    match k, hk with
    | 0, _ => exact hnd.1.1
    | 1, _ => exact hnd.1.2
    | 2, _ => exact hnd.2
  by_cases hz : x1 = 0
  · subst hz
    refine ⟨0, 0, 1, 1, rfl, by omega, by omega, by omega, by omega, fun x y hx hy _ => ?_⟩
    exact same x y hx hy (by omega)
  · rw [ite_eq_right (by simpa using hz)]
    refine ⟨x0, y0, x1 - x0, y1 - y0, rfl, by omega, by omega, by omega, by omega,
      fun x y hx hy hout => same x y hx hy (by omega)⟩

/-! ## 消去、画面の比較 -/

theorem clearRect_full (width height : Nat) (c : ByteArray) (hc : c.size = width * height * 4) :
    clearRect width height 0 0 width height c = ⟨Array.replicate (width * height * 4) 0⟩ := by
  have step : ∀ (d : ByteArray) (m : Nat), m < d.size → (∀ j, j < m → d[j]! = 0) →
      (d.set! m 0).size = d.size ∧ ∀ j, j < m + 1 → (d.set! m 0)[j]! = 0 := by
    intro d m hm h
    refine ⟨bsize_set _ _ _, fun j hj => ?_⟩
    rw [bget_set _ _ _ _ hm]
    split
    · rfl
    · exact h j (by omega)
  let Z := fun (m : Nat) (d : ByteArray) => d.size = width * height * 4 ∧ ∀ j, j < m → d[j]! = 0
  have H : Z (height * width * 4) (clearRect width height 0 0 width height c) := by
    unfold clearRect
    rw [Nat.zero_add, Nat.zero_add, Nat.min_self, Nat.min_self]
    refine iter_induct _ _ (fun y d => Z (y * width * 4) d) ?_ 0 c (Nat.zero_le _)
      ⟨hc, fun j hj => by omega⟩
    intro y d hy hd
    have hx : Z ((y * width + width) * 4)
        (iter (fun c x => iter (fun c k => c.set! ((y * width + x) * 4 + k) 0) 4 0 c) width 0 d) := by
      refine iter_induct _ _ (fun x d => Z ((y * width + x) * 4) d) ?_ 0 d (Nat.zero_le _)
        (by simpa using hd)
      intro x d hx hd
      have hk : Z ((y * width + x) * 4 + 4)
          (iter (fun c k => c.set! ((y * width + x) * 4 + k) 0) 4 0 d) := by
        refine iter_induct _ _ (fun k d => Z ((y * width + x) * 4 + k) d) ?_ 0 d (Nat.zero_le _)
          (by simpa using hd)
        intro k d hk ⟨s, z⟩
        have := pos_lt hx hy
        obtain ⟨s', z'⟩ := step d _ (by omega) z
        exact ⟨s'.trans s, z'⟩
      have e : (y * width + (x + 1)) * 4 = (y * width + x) * 4 + 4 := by omega
      simp only [e]; exact hk
    have e : (y + 1) * width * 4 = (y * width + width) * 4 := by rw [Nat.add_mul, Nat.one_mul]
    simp only [e]; exact hx
  obtain ⟨hs, hz⟩ := H
  apply ByteArray.ext
  apply Array.ext
  · simpa using hs
  · intro i h1 h2
    have hi : i < (clearRect width height 0 0 width height c).size := h1
    have := hz i (by rw [Nat.mul_comm height]; omega)
    rw [getElem!_pos _ i hi] at this
    rw [Array.getElem_replicate]
    exact this

theorem screen_ext (width height : Nat) (a b : ByteArray) (ha : a.size = width * height * 4)
    (hb : b.size = width * height * 4)
    (h : ∀ x y k, x < width → y < height → k < 4 →
      a[(y * width + x) * 4 + k]! = b[(y * width + x) * 4 + k]!) : a = b := by
  apply ByteArray.ext
  apply Array.ext
  · exact ha.trans hb.symm
  · intro j h1 h2
    have hj : j < width * height * 4 := ha ▸ h1
    have hw : 0 < width := by
      cases width with
      | zero => simp at hj
      | succ => omega
    have hx : j / 4 % width < width := Nat.mod_lt _ hw
    have hy : j / 4 / width < height := Nat.div_lt_of_lt_mul (by omega)
    have e : (j / 4 / width * width + j / 4 % width) * 4 + j % 4 = j := by
      rw [Nat.mul_comm (j / 4 / width), Nat.div_add_mod]; omega
    have := h _ _ _ hx hy (Nat.mod_lt j (by omega : 0 < 4))
    rw [e, getElem!_pos a j h1, getElem!_pos b j h2] at this
    exact this

theorem opaque_spec (r : ByteArray) (h : opaque_ r = true) :
    ∀ p, p < r.size / 4 → ¬ r[4 * p + 3]! < 128 := by
  have := iter_induct (fun b i => b && !decide (r[4 * i + 3]! < 128)) (r.size / 4)
    (fun i b => b = true → ∀ p, p < i → ¬ r[4 * p + 3]! < 128)
    (fun i b _ ih hb p hp => by
      rw [Bool.and_eq_true] at hb
      by_cases e : p = i
      · subst e; simpa using hb.2
      · exact ih hb.1 p (by omega)) 0 true (Nat.zero_le _) (fun _ p hp => by omega)
  exact this h

/-! ## 劣化しないアニメーション -/

def solidOf (a : Animation) : Bool := a.frames.all (opaque_ ·.rgba)

/-- 色表に収まり、そのまま書ける条件 -/
structure Lossless (a : Animation) : Prop where
  width : 0 < a.width ∧ a.width ≤ 65535
  height : 0 < a.height ∧ a.height ≤ 65535
  count : 0 < a.frames.size
  area : a.width * a.height * a.frames.size ≤ maxPixels
  size : ∀ f ∈ a.frames, f.rgba.size = a.width * a.height * 4
  delay : ∀ f ∈ a.frames, f.delay ≤ 65535
  loop : ∀ n, a.loop = some n → n ≤ 65535
  /-- 各画素は、不透明（アルファ 255）か、4 バイトとも 0 -/
  pixel : ∀ f ∈ a.frames, ∀ x y, x < a.width → y < a.height →
    f.rgba[(y * a.width + x) * 4 + 3]! = 255 ∨
      ∀ k, k < 4 → f.rgba[(y * a.width + x) * 4 + k]! = 0
  /-- 色数は、透過色が要らなければ 256 以下、要るなら 255 以下 -/
  colors : ∀ f ∈ a.frames, ∃ used : List Nat,
    used.length ≤ (if solidOf a then 256 else 255) ∧
    ∀ x y, x < a.width → y < a.height → ∀ c, color f.rgba a.width x y = some c → c ∈ used

/-! ## 1 フレーム -/

def wordBytes (v : Nat) : List UInt8 := [v.toUInt8, (v >>> 8).toUInt8]

theorem data_word (b : ByteArray) (v : Nat) :
    (pushWord b v).data.toList = b.data.toList ++ wordBytes v := by
  simp [pushWord, data_push, wordBytes]

theorem reads_word' (v : Nat) (hv : v < 65536) : Reads word (wordBytes v) v := reads_word v hv

theorem reads_except {α} (a : α) : Reads (liftM (Except.ok a : Except String α) : M α) [] a :=
  fun _ _ _ => rfl

theorem reads_chunks (data out : ByteArray) : ∃ B : List UInt8,
    (chunks data 0 out).data.toList = out.data.toList ++ B ∧ Reads subBlocks B data := by
  obtain ⟨B, h1, h2⟩ := chunks_spec data 0 out
  refine ⟨B, h1, reads_subBlocks fun fuel hf => ?_⟩
  have := h2 fuel .empty hf
  simpa using this

theorem reads_gce (st : State) (b0 b1 b2 b3 : UInt8) :
    Reads (extension st) [0xf9, 4, b0, b1, b2, b3, 0]
      { st with
        disposal := (b0.toNat >>> 2) &&& 7
        delay := b1.toNat + 256 * b2.toNat
        transparent := if b0 &&& 1 != 0 then some b3.toNat else none } := by
  refine reads_bind (l := [0xf9]) (reads_byte 0xf9) ?_
  refine reads_bind (l := [4]) (reads_byte 4) ?_
  refine reads_bind (l := [b0, b1, b2, b3]) (l' := [0]) (reads_take _ 4 rfl (by simp)) ?_
  have hsub : Reads subBlocks [0] .empty := by
    obtain ⟨B, h1, h2⟩ := reads_chunks .empty .empty
    have : B = [0] := by
      have e : (chunks .empty 0 .empty).data.toList = [0] := by
        rw [chunks, ite_eq_right (by simp)]; rfl
      simpa [e] using h1.symm
    exact this ▸ h2
  refine reads_bind (l := [0]) (l' := []) hsub ?_
  exact reads_pure _

theorem flag_facts : ∀ bits ∈ List.range' 1 8,
    let f := (0x80 + bits - 1).toUInt8.toNat
    (f &&& 0x80 != 0) = true ∧ 3 <<< ((f &&& 7) + 1) = 3 <<< bits ∧
    (f &&& 0x40 != 0) = false := by decide +kernel

theorem gce_facts : ∀ d ∈ [1, 2], ∀ t ∈ [false, true],
    let b := (d * 4 + (if t then 1 else 0)).toUInt8
    (b.toNat >>> 2) &&& 7 = d ∧ (b &&& 1 != 0) = t := by decide +kernel

theorem reads_image (W H : Nat) (global : ByteArray) (st : State) (left top w h bits m : Nat)
    (palette pixels canvas : ByteArray) (B : List UInt8)
    (hl : left < 65536) (ht : top < 65536) (hw : w < 65536) (hh : h < 65536)
    (hbits : bits ∈ List.range' 1 8) (hpal : palette.size = 3 <<< bits)
    (harea : ¬ (w * h > maxPixels || (st.frames.size + 1) * W * H > maxPixels) = true)
    (hB : Reads subBlocks B (lzwEncode pixels m))
    (hlzw : lzwDecode (lzwEncode pixels m) m (w * h) = .ok pixels)
    (hm : m < 256) (hdis : st.disposal ≠ 3)
    (hdraw : draw ⟨W, H, left, top, w, h, #[], palette, st.transparent, pixels⟩ st.canvas
      = .ok canvas) :
    Reads (image W H global st)
      (wordBytes left ++ (wordBytes top ++ (wordBytes w ++ (wordBytes h ++
        ([(0x80 + bits - 1).toUInt8] ++ (palette.data.toList ++ ([m.toUInt8] ++ B)))))))
      { canvas := if st.disposal == 2 then clearRect W H left top w h canvas else canvas
        frames := st.frames.push { rgba := canvas, delay := st.delay }
        loop := st.loop } := by
  obtain ⟨f1, f2, f3⟩ := flag_facts bits hbits
  obtain ⟨cv, frames, lp, delay, disposal, transparent⟩ := st
  simp only at harea hdis hdraw ⊢
  refine reads_bind (reads_word' _ hl) ?_
  refine reads_bind (reads_word' _ ht) ?_
  refine reads_bind (reads_word' _ hw) ?_
  refine reads_bind (reads_word' _ hh) ?_
  refine reads_bind (reads_byte _) ?_
  simp only [f1, f2, ite_true]
  have hne : palette.data.toList ≠ [] := by
    intro h0
    have : palette.size = 0 := by
      show palette.data.toList.length = 0
      rw [h0]; rfl
    rw [hpal, Nat.shiftLeft_eq] at this
    have := Nat.two_pow_pos bits
    omega
  have htake : Reads (take (3 <<< bits)) palette.data.toList palette := by
    have := reads_take palette.data.toList (3 <<< bits) hpal hne
    simpa using this
  refine reads_bind htake ?_
  have hmm : m.toUInt8.toNat = m := by rw [Nat.toUInt8_eq, UInt8.toNat_ofNat']; omega
  have hmb : Reads byte [m.toUInt8] m := by
    have := reads_byte m.toUInt8
    rwa [hmm] at this
  refine reads_bind hmb ?_
  refine reads_bind (l' := []) hB ?_ |> fun x => by simpa using x
  rw [ite_eq_right (show ¬ (maxPixels < w * h ∨ maxPixels < (frames.size + 1) * W * H) by
    simpa using harea)]
  rw [hlzw]
  refine reads_bind (l := []) (l' := []) (reads_except _) ?_
  have q : (127 + bits) % 256 &&& 64 = 0 := by
    have := List.mem_range'_1.mp hbits
    have : ∀ b ∈ List.range' 1 8, (127 + b) % 256 &&& 64 = 0 := by decide
    exact this bits hbits
  intro data pos _
  simp [q, hdis, hdraw]
  rfl

/-- `i` 番目のフレームを読む前の画面 -/
def Before (a : Animation) (i : Nat) (canvas : ByteArray) : Prop :=
  if solidOf a = true ∧ 0 < i then canvas = a.frames[i - 1]!.rgba
  else canvas = ⟨Array.replicate (a.width * a.height * 4) 0⟩

/-- `i` 番目のフレームを読む前の状態 -/
structure Ready (a : Animation) (i : Nat) (st : State) : Prop where
  canvas : Before a i st.canvas
  frames : st.frames = a.frames.extract 0 i
  loop : st.loop = a.loop
  delay : st.delay = 0
  disposal : st.disposal = 0
  transparent : st.transparent = none

theorem frame_spec (a : Animation) (ha : Lossless a) (i : Nat) (hi : i < a.frames.size)
    (st : State) (hst : Ready a i st) (global : ByteArray) :
    ∃ (E I : List UInt8) (st1 st2 : State),
      (frameBytes a.width a.height (solidOf a) a.frames i).data.toList = 0x21 :: E ++ 0x2c :: I ∧
      Reads (extension st) E st1 ∧ Reads (image a.width a.height global st1) I st2 ∧
      Ready a (i + 1) st2 := by
  obtain ⟨hcv, hfr, hlp, hdl, hds, htr⟩ := hst
  have hmem : ∀ j, j < a.frames.size → a.frames[j]! ∈ a.frames := fun j hj => by
    rw [getElem!_pos a.frames j hj]; exact Array.getElem_mem hj
  have hf := hmem i hi
  have hfsize := ha.size _ hf
  -- 不透明な動画では、すべての画素のアルファが 255
  have halpha : solidOf a = true → ∀ j, j < a.frames.size → ∀ x y, x < a.width → y < a.height →
      a.frames[j]!.rgba[(y * a.width + x) * 4 + 3]! = 255 := by
    intro hs j hj x y hx hy
    have hop : opaque_ a.frames[j]!.rgba = true := by
      have := Array.all_eq_true.mp hs j hj
      rwa [getElem!_pos a.frames j hj]
    have hq := pos_lt hx hy
    have h1 := opaque_spec _ hop (y * a.width + x) (by rw [ha.size _ (hmem j hj)]; omega)
    rw [Nat.mul_comm 4] at h1
    rcases ha.pixel _ (hmem j hj) x y hx hy with h | h
    · exact h
    · exact absurd (by rw [h 3 (by omega)]; decide) h1
  -- 描く矩形
  obtain ⟨l, t, w, h, hrect, hw0, hh0, hlw, hth, hout⟩ :
      ∃ l t w h, (if (solidOf a && decide (i > 0)) = true then
          changed a.frames[i - 1]!.rgba a.frames[i]!.rgba a.width a.height
        else (0, 0, a.width, a.height)) = (l, t, w, h) ∧ 0 < w ∧ 0 < h ∧
        l + w ≤ a.width ∧ t + h ≤ a.height ∧
        ∀ x y, x < a.width → y < a.height → ¬ (l ≤ x ∧ x < l + w ∧ t ≤ y ∧ y < t + h) →
          (solidOf a = true ∧ 0 < i) ∧ ∀ k, k < 3 →
            a.frames[i - 1]!.rgba[(y * a.width + x) * 4 + k]!
              = a.frames[i]!.rgba[(y * a.width + x) * 4 + k]! := by
    by_cases hc : (solidOf a && decide (i > 0)) = true
    · obtain ⟨l, t, w, h, e, h1, h2, h3, h4, h5⟩ :=
        changed_spec a.frames[i - 1]!.rgba a.frames[i]!.rgba _ _ ha.width.1 ha.height.1
      refine ⟨l, t, w, h, by rw [ite_eq_left hc, e], h1, h2, h3, h4, fun x y hx hy ho => ?_⟩
      exact ⟨by simpa using hc, h5 x y hx hy ho⟩
    · refine ⟨0, 0, a.width, a.height, ite_eq_right hc, ha.width.1, ha.height.1, by omega,
        by omega, fun x y hx hy ho => ?_⟩
      exact absurd ⟨by omega, by omega, by omega, by omega⟩ ho
  -- 色番号にする
  obtain ⟨used, hulen, huin⟩ := ha.colors _ hf
  have hcoord : ∀ q, q < w * h → l + q % w < a.width ∧ t + q / w < a.height := by
    intro q hq
    have h1 := Nat.mod_lt q hw0
    have h2 : q / w < h := Nat.div_lt_of_lt_mul hq
    omega
  have hwh : 0 < w * h := Nat.mul_pos hw0 hh0
  obtain ⟨n, pal, pixels, hidx, hpsize, hnpos, hn256, hpx, hpix⟩ :=
    index_spec a.frames[i]!.rgba a.width l t w h (!solidOf a) used _ rfl hwh
      (by cases hs : solidOf a <;> simpa [hs] using hulen)
      (fun q c hq hc => huin _ _ (hcoord q hq).1 (hcoord q hq).2 c hc)
      (fun hr q hq => by
        have hs : solidOf a = true := by simpa using hr
        have h255 := halpha hs i hi _ _ (hcoord q hq).1 (hcoord q hq).2
        simp only [color]
        rw [h255]
        rw [ite_eq_right (by decide)]
        exact fun h => by cases h)
  have hcount : pal.size / 3 = n + (!solidOf a).toNat := by omega
  obtain ⟨b1, b8, bn⟩ := bits_spec (n + (!solidOf a).toNat) (List.mem_range.mpr (by omega))
  generalize hbits : bitsFor (n + (!solidOf a).toNat) 8 1 = bits at b1 b8 bn
  rw [Nat.one_shiftLeft] at bn
  have hbmem : bits ∈ List.range' 1 8 := by rw [List.mem_range'_1]; omega
  have h3b : pal.size ≤ 3 <<< bits := by rw [Nat.shiftLeft_eq]; omega
  let pad : ByteArray := ⟨Array.replicate ((3 <<< bits) - pal.size) 0⟩
  let palette := pal.append pad
  have hpalette : palette.size = 3 <<< bits := by
    have : palette.data.toList = pal.data.toList ++ pad.data.toList := data_app _ _
    show palette.data.toList.length = _
    rw [this, List.length_append]
    show pal.size + (Array.replicate ((3 <<< bits) - pal.size) (0 : UInt8)).toList.length = _
    simp; omega
  -- 圧縮
  have hm2 : 2 ≤ max 2 bits := Nat.le_max_left _ _
  have hm8 : max 2 bits ≤ 8 := by omega
  have hlzw := lzwDecode_lzwEncode pixels (max 2 bits) hm2 hm8 (by omega) (by
    intro v hv
    obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hv
    have hq' : q < w * h := by rw [← hpx]; exact hq
    have h1 := (hpix q hq').1
    have hq'' : q < pixels.size := hq
    rw [getElem!_pos pixels q hq''] at h1
    have h2 : 2 ^ bits ≤ 2 ^ max 2 bits := Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
    exact Nat.lt_of_lt_of_le h1 (Nat.le_trans bn h2))
  rw [hpx] at hlzw
  -- 描画
  let transparent : Option Nat := if (!solidOf a) = true then some n else none
  have hcsize : st.canvas.size = a.width * a.height * 4 := by
    unfold Before at hcv
    split at hcv
    · rw [hcv]; exact ha.size _ (hmem _ (by omega))
    · rw [hcv]; show (Array.replicate _ _).size = _; simp
  have hpalget : ∀ j, j < pal.size → palette[j]! = pal[j]! := by
    intro j hj
    have e : palette.data = pal.data ++ pad.data := by
      apply Array.toList_inj.mp
      rw [Array.toList_append]; exact data_app _ _
    have hj' : j < pal.data.size := hj
    rw [bget, bget, e]
    simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]
    rw [Array.getElem?_append_left hj']
  obtain ⟨canvas, hdraw, hdsize, hdrawn⟩ := draw_spec
    ⟨a.width, a.height, l, t, w, h, #[], palette, transparent, pixels⟩ st.canvas rfl hlw hth hcsize
    (fun q hq htq => by
      have h1 := hpix q hq
      have h2 : pixels[q]!.toNat < n := by
        cases hc : color a.frames[i]!.rgba a.width (l + q % w) (t + q / w) with
        | none =>
          simp only [hc] at h1
          have : transparent = some pixels[q]!.toNat := by
            simp only [transparent, h1.2.1, ite_true, h1.2.2]
          exact absurd this htq
        | some c => simp only [hc] at h1; exact h1.2.1
      show 3 * pixels[q]!.toNat + 2 < palette.size
      rw [hpalette]; omega)
  have hcanvas : canvas = a.frames[i]!.rgba := by
    refine screen_ext a.width a.height _ _ (hdsize.trans hcsize) hfsize fun x y k hx hy hk => ?_
    rw [hdrawn x y k hx hy hk]
    simp only
    by_cases hin : l ≤ x ∧ x < l + w ∧ t ≤ y ∧ y < t + h
    · obtain ⟨x1, x2, y1, y2⟩ := hin
      generalize hq : (y - t) * w + (x - l) = q
      obtain ⟨ex, ey⟩ := (local_index (w := w) (x := x - l) (y := y - t) (i := q) (by omega)).mp hq
      have hqlt : q < w * h := by
        rw [← hq]; exact pos_lt (by omega) (by omega)
      have hxq : l + q % w = x := by omega
      have hyq : t + q / w = y := by omega
      have h1 := (hpix q hqlt).2
      simp only [hxq, hyq] at h1
      cases hc : color a.frames[i]!.rgba a.width x y with
      | none =>
        simp only [hc] at h1
        obtain ⟨hr, hpn⟩ := h1
        have htq : transparent = some pixels[q]!.toNat := by
          simp only [transparent, hr, ite_true, hpn]
        rw [ite_eq_right (fun hh => hh.2.2.2.2 htq)]
        have hz : ∀ k, k < 4 → a.frames[i]!.rgba[(y * a.width + x) * 4 + k]! = 0 := by
          rcases ha.pixel _ hf x y hx hy with h255 | h0
          · simp only [color] at hc
            rw [h255, ite_eq_right (by decide)] at hc
            cases hc
          · exact h0
        have hns : solidOf a = false := by simpa using hr
        unfold Before at hcv
        rw [ite_eq_right (by simp [hns])] at hcv
        rw [hz k hk, hcv, bget]
        have hq' := pos_lt hx hy
        have hidx : (y * a.width + x) * 4 + k < a.width * a.height * 4 := by omega
        simp [Array.getElem!_eq_getD, hidx]
      | some c =>
        simp only [hc] at h1
        obtain ⟨hlt, hcol⟩ := h1
        have htq : transparent ≠ some pixels[q]!.toNat := by
          simp only [transparent]
          split
          · intro hh; injection hh with hh; omega
          · exact fun hh => by cases hh
        rw [ite_eq_left ⟨x1, x2, y1, hqlt, htq⟩]
        have h255 : a.frames[i]!.rgba[(y * a.width + x) * 4 + 3]! = 255 := by
          rcases ha.pixel _ hf x y hx hy with h255 | h0
          · exact h255
          · simp only [color] at hc
            rw [h0 3 (by omega), ite_eq_left (by decide)] at hc
            cases hc
        have hce : c = a.frames[i]!.rgba[(y * a.width + x) * 4]!.toNat <<< 16 |||
            a.frames[i]!.rgba[(y * a.width + x) * 4 + 1]!.toNat <<< 8 |||
            a.frames[i]!.rgba[(y * a.width + x) * 4 + 2]!.toNat := by
          simp only [color] at hc
          rw [h255, ite_eq_right (by decide)] at hc
          injection hc with hc
          exact hc.symm
        obtain ⟨c0, c1, c2⟩ := rgb_channels a.frames[i]!.rgba[(y * a.width + x) * 4]!
          a.frames[i]!.rgba[(y * a.width + x) * 4 + 1]!
          a.frames[i]!.rgba[(y * a.width + x) * 4 + 2]!
        rw [← hce] at c0 c1 c2
        simp only [pixelByte]
        by_cases hk3 : k < 3
        · rw [ite_eq_left hk3, hpalget _ (by omega), hcol k hk3]
          match k, hk3 with
          | 0, _ => exact c0
          | 1, _ => exact c1
          | 2, _ => exact c2
        · have : k = 3 := by omega
          subst this
          rw [ite_eq_right (by omega)]
          exact h255.symm
    · rw [ite_eq_right (fun hh => hin ⟨hh.1, hh.2.1, hh.2.2.1, by
        have h1 := hh.2.2.2.1
        have h2 := hh.1
        have h3 := hh.2.1
        have h4 := hh.2.2.1
        have : (y - t) * w + (x - l) < w * h := h1
        have h5 : y - t < h := by
          apply Nat.lt_of_mul_lt_mul_left (a := w)
          rw [Nat.mul_comm w (y - t)]; omega
        omega⟩)]
      obtain ⟨⟨hs, hi0⟩, hsame⟩ := hout x y hx hy hin
      unfold Before at hcv
      rw [ite_eq_left ⟨hs, hi0⟩] at hcv
      rw [hcv]
      by_cases hk3 : k < 3
      · exact hsame k hk3
      · have : k = 3 := by omega
        subst this
        rw [halpha hs (i - 1) (by omega) x y hx hy, halpha hs i hi x y hx hy]
  -- バイト列
  let o0 : ByteArray := ByteArray.empty |>.push 0x21 |>.push 0xf9 |>.push 4
    |>.push (((if solidOf a then 1 else 2) * 4 + (if transparent.isSome then 1 else 0)).toUInt8)
  let o1 : ByteArray := pushWord o0 a.frames[i]!.delay |>.push (transparent.getD 0).toUInt8 |>.push 0
  let o2 : ByteArray := pushWord (pushWord (pushWord (pushWord (o1.push 0x2c) l) t) w) h
  let pre : ByteArray := (((o2.push (0x80 + bits - 1).toUInt8).append pal).append pad).push
    (max 2 bits).toUInt8
  obtain ⟨B, hB, hBr⟩ := reads_chunks (lzwEncode pixels (max 2 bits)) pre
  let d : Nat := if solidOf a then 1 else 2
  let tr : Bool := !solidOf a
  have hsome : transparent.isSome = tr := by
    simp only [transparent, tr]; split <;> simp_all
  have hdmem : d ∈ [1, 2] := by simp only [d]; split <;> simp
  obtain ⟨g1, g2⟩ := gce_facts d hdmem tr (by cases tr <;> simp)
  have hdelay : a.frames[i]!.delay < 65536 := by have := ha.delay _ hf; omega
  let b0 : UInt8 := (d * 4 + (if tr then 1 else 0)).toUInt8
  let b3 : UInt8 := (transparent.getD 0).toUInt8
  let st1 : State := { st with
    disposal := (b0.toNat >>> 2) &&& 7
    delay := a.frames[i]!.delay.toUInt8.toNat + 256 * (a.frames[i]!.delay >>> 8).toUInt8.toNat
    transparent := if b0 &&& 1 != 0 then some b3.toNat else none }
  have hst1d : st1.disposal = d := g1
  have hst1l : st1.delay = a.frames[i]!.delay := by
    show a.frames[i]!.delay.toUInt8.toNat + 256 * (a.frames[i]!.delay >>> 8).toUInt8.toNat = _
    rw [Nat.toUInt8_eq, Nat.toUInt8_eq, UInt8.toNat_ofNat', UInt8.toNat_ofNat',
      Nat.shiftRight_eq_div_pow]
    omega
  have hst1t : st1.transparent = transparent := by
    show (if b0 &&& 1 != 0 then some b3.toNat else none) = transparent
    rw [g2]
    simp only [transparent, tr, b3]
    cases hs : solidOf a with
    | true => simp
    | false =>
      have : n < 256 := by simp [hs] at hn256; omega
      simp [Nat.mod_eq_of_lt this]
  have harea : ¬ (w * h > maxPixels || (st1.frames.size + 1) * a.width * a.height > maxPixels)
      = true := by
    have h1 : w * h ≤ a.width * a.height := Nat.mul_le_mul (by omega) (by omega)
    have h2 : a.width * a.height ≤ maxPixels :=
      Nat.le_trans (Nat.le_mul_of_pos_right _ ha.count) ha.area
    have h3 : st1.frames.size = i := by
      show st.frames.size = i
      rw [hfr]; simp; omega
    have h4 : (i + 1) * a.width * a.height ≤ maxPixels := by
      refine Nat.le_trans ?_ ha.area
      rw [Nat.mul_assoc, Nat.mul_comm (i + 1)]
      exact Nat.mul_le_mul_left _ hi
    rw [h3]
    simp; omega
  have himg := reads_image a.width a.height global st1 l t w h bits (max 2 bits) palette pixels
    canvas B (by have := ha.width.2; omega) (by have := ha.height.2; omega)
    (by have := ha.width.2; omega) (by have := ha.height.2; omega) hbmem hpalette harea hBr hlzw
    (by omega) (by rw [hst1d]; simp only [d]; split <;> omega)
    (by rw [hst1t]; exact hdraw)
  refine ⟨[0xf9, 4, b0, a.frames[i]!.delay.toUInt8, (a.frames[i]!.delay >>> 8).toUInt8, b3, 0],
    _, st1, _, ?_, reads_gce st _ _ _ _, himg, ?_⟩
  · have e : frameBytes a.width a.height (solidOf a) a.frames i
        = chunks (lzwEncode pixels (max 2 bits)) 0 pre := by
      unfold frameBytes
      simp only [hrect, hidx]
      simp only [hcount, hbits]
      rfl
    rw [e, hB]
    have hp : palette.data.toList = pal.data.toList ++ pad.data.toList := data_app _ _
    simp only [pre, o2, o1, o0, data_push, data_word, data_app, hsome, hp, b0, b3, d]
    simp [wordBytes]
  · refine ⟨?_, ?_, ?_, rfl, rfl, rfl⟩
    · have hnext : (if (st1.disposal == 2) = true then clearRect a.width a.height l t w h canvas
          else canvas) = (if solidOf a then a.frames[i]!.rgba
            else ⟨Array.replicate (a.width * a.height * 4) 0⟩) := by
        rw [hst1d]
        cases hs : solidOf a with
        | true => simp [d, hs, hcanvas]
        | false =>
          have hfull : (l, t, w, h) = (0, 0, a.width, a.height) := by
            rw [← hrect, ite_eq_right (by simp [hs])]
          obtain ⟨rfl, rfl, rfl, rfl⟩ : l = 0 ∧ t = 0 ∧ w = a.width ∧ h = a.height := by
            simpa using hfull
          simp [d, hs, clearRect_full _ _ canvas (hdsize.trans hcsize)]
      show Before a (i + 1) _
      unfold Before
      rw [hnext]
      cases hs : solidOf a <;> simp
    · show st.frames.push { rgba := canvas, delay := st1.delay } = a.frames.extract 0 (i + 1)
      rw [hst1l, hcanvas, hfr, getElem!_pos a.frames i hi]
      exact Array.push_extract_getElem hi |>.trans (by simp)
    · exact hlp

/-! ## ファイル全体 -/

theorem blocks_frames (a : Animation) (ha : Lossless a) (global : ByteArray) (i : Nat)
    (hi : i ≤ a.frames.size) (out : ByteArray) :
    ∃ B : List UInt8,
      (iter (fun out j => out.append (frameBytes a.width a.height (solidOf a) a.frames j))
        a.frames.size i out).data.toList = out.data.toList ++ B ∧
      ∀ st fuel, Ready a i st → B.length + 1 ≤ fuel → ∃ st' : State,
        st'.frames = a.frames ∧ st'.loop = a.loop ∧
        Reads (blocks a.width a.height global fuel st) (B ++ [0x3b]) st' := by
  induction hk : a.frames.size - i generalizing i out with
  | zero =>
    have : i = a.frames.size := by omega
    subst this
    refine ⟨[], by rw [iter, ite_eq_right (Nat.lt_irrefl _)]; simp, fun st fuel hst hf => ?_⟩
    refine ⟨st, by rw [hst.frames]; simp, hst.loop, ?_⟩
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    exact reads_bind (l := [0x3b]) (l' := []) (reads_byte 0x3b) (reads_pure st)
  | succ k ih =>
    have hlt : i < a.frames.size := by omega
    obtain ⟨B, hB, hr⟩ := ih (i + 1) hlt
      (out.append (frameBytes a.width a.height (solidOf a) a.frames i)) (by omega)
    refine ⟨(frameBytes a.width a.height (solidOf a) a.frames i).data.toList ++ B, ?_,
      fun st fuel hst hf => ?_⟩
    · rw [iter, ite_eq_left hlt, hB, data_app, List.append_assoc]
    · obtain ⟨E, I, st1, st2, he, r1, r2, hst2⟩ := frame_spec a ha i hlt st hst global
      rw [he] at hf ⊢
      simp only [List.length_append, List.length_cons] at hf
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 + 1 := ⟨fuel - 2, by omega⟩
      obtain ⟨st', h1, h2, h3⟩ := hr st2 f hst2 (by omega)
      refine ⟨st', h1, h2, ?_⟩
      have e : 0x21 :: E ++ 0x2c :: I ++ B ++ [(0x3b : UInt8)]
          = [0x21] ++ (E ++ ([0x2c] ++ (I ++ (B ++ [0x3b])))) := by simp
      rw [e]
      refine reads_bind (reads_byte 0x21) ?_
      refine reads_bind r1 ?_
      refine reads_bind (reads_byte 0x2c) ?_
      exact reads_bind r2 h3

theorem reads_loopExt (st : State) (n : Nat) (hn : n < 65536) :
    Reads (extension st)
      ([(0xff : UInt8)] ++ ([(11 : UInt8)] ++ ("NETSCAPE2.0".toUTF8.data.toList ++ [3, 1, n.toUInt8, (n >>> 8).toUInt8, 0])))
      { st with loop := some n } := by
  refine reads_bind (reads_byte 0xff) ?_
  refine reads_bind (reads_byte 11) ?_
  have htake : Reads (take 11) "NETSCAPE2.0".toUTF8.data.toList "NETSCAPE2.0".toUTF8 := by
    have := reads_take "NETSCAPE2.0".toUTF8.data.toList 11 (by decide +kernel) (by decide +kernel)
    simpa using this
  refine reads_bind htake ?_
  have hsub : Reads subBlocks [3, 1, n.toUInt8, (n >>> 8).toUInt8, 0]
      ⟨#[1, n.toUInt8, (n >>> 8).toUInt8]⟩ := by
    refine reads_subBlocks fun fuel hf => ?_
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 + 1 := ⟨fuel - 2, by simp at hf; omega⟩
    refine reads_bind (l := [3]) (reads_byte 3) ?_
    refine reads_bind (l := [1, n.toUInt8, (n >>> 8).toUInt8]) (l' := [0])
      (reads_take _ 3 rfl (by simp)) ?_
    refine reads_bind (l := [0]) (l' := []) (reads_byte 0) ?_
    exact reads_pure _
  refine reads_bind (l' := []) hsub ?_ |> fun x => by simpa using x
  have e : n.toUInt8.toNat + 256 * (n >>> 8).toUInt8.toNat = n := by
    rw [Nat.toUInt8_eq, Nat.toUInt8_eq, UInt8.toNat_ofNat', UInt8.toNat_ofNat',
      Nat.shiftRight_eq_div_pow]
    omega
  have h1 : ((11 : UInt8).toNat == 0) = false := by decide
  have h2 : ((0xff : UInt8).toNat == 0xf9) = false := by decide
  try simp only [h1, h2, Bool.false_and, Bool.false_eq_true, ite_false]
  show Reads (pure { st with loop := some (n.toUInt8.toNat + 256 * (n >>> 8).toUInt8.toNat) }) []
    { st with loop := some n }
  rw [e]
  exact reads_pure _

theorem reads_size {α} {f : Nat → M α} {l : List UInt8} {b : α}
    (h : ∀ s, l.length ≤ s → Reads (f s) l b) :
    Reads (do f ((← get).data.size)) l b := by
  intro data pos hp
  have : l.length ≤ data.size := by
    have := hp.length_le
    rw [List.length_drop] at this
    have e : data.data.toList.length = data.size := rfl
    omega
  exact h _ this data pos hp

/-- 色数が色表に収まるアニメーションは、必ず書き出せて、読み直すと元に戻る -/
theorem decode_encode (a : Animation) (ha : Lossless a) :
    ∃ file, encode a = .ok file ∧ decode file = .ok a := by
  have hsolid : a.frames.all (opaque_ ·.rgba) = solidOf a := rfl
  let file := (iter (fun out j => out.append (frameBytes a.width a.height (solidOf a) a.frames j))
    a.frames.size 0 (header a.width a.height a.loop)).push 0x3b
  have henc : encode a = .ok file := by
    have hw := ha.width
    have hh := ha.height
    have c1 : ¬ (a.width == 0 || a.height == 0 || decide (a.width > 65535)
        || decide (a.height > 65535) || decide (a.width * a.height * a.frames.size > maxPixels))
        = true := by
      have := ha.area
      simp; omega
    have c2 : ¬ a.frames.isEmpty = true := by
      have := ha.count
      simp [Array.isEmpty]; intro h; rw [h] at this; simp at this
    have c3 : ¬ a.frames.any (·.rgba.size != a.width * a.height * 4) = true := by
      rw [Array.any_eq_true]
      rintro ⟨j, hj, h⟩
      have := ha.size _ (Array.getElem_mem hj)
      simp [this] at h
    have c4 : ¬ (a.frames.any (·.delay > 65535) || a.loop.any (· > 65535)) = true := by
      rw [Bool.or_eq_true, not_or]
      refine ⟨?_, ?_⟩
      · rw [Array.any_eq_true]
        rintro ⟨j, hj, h⟩
        have := ha.delay _ (Array.getElem_mem hj)
        simp at h; omega
      · cases hl : a.loop with
        | none => simp
        | some n => have := ha.loop n hl; simp; omega
    unfold encode
    obtain ⟨width, height, frames, loop⟩ := a
    simp only at c1 c2 c3 c4 ⊢
    rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_right c4]
    rfl
  refine ⟨file, henc, ?_⟩
  obtain ⟨B, hB, hr⟩ := blocks_frames a ha .empty 0 (Nat.zero_le _)
    (header a.width a.height a.loop)
  -- 繰り返しの指定
  let X : List UInt8 := match a.loop with
    | some n => 0x21 :: ([(0xff : UInt8)] ++ ([(11 : UInt8)] ++ ("NETSCAPE2.0".toUTF8.data.toList
        ++ [3, 1, n.toUInt8, (n >>> 8).toUInt8, 0])))
    | none => []
  have hhead : (header a.width a.height a.loop).data.toList
      = "GIF89a".toUTF8.data.toList ++ (wordBytes a.width ++ (wordBytes a.height
        ++ ([0] ++ ([0] ++ ([0] ++ X))))) := by
    unfold header
    cases hl : a.loop with
    | none => simp [X, hl, data_push, data_word]
    | some n =>
      simp only [X, hl, data_push, data_word, data_app, wordBytes]
      simp
  have hfile : file.data.toList = "GIF89a".toUTF8.data.toList ++ (wordBytes a.width
      ++ (wordBytes a.height ++ ([0] ++ ([0] ++ ([0] ++ (X ++ (B ++ [0x3b]))))))) := by
    simp only [file, data_push, hB, hhead, List.append_assoc]
  have hblocks : ∀ fuel, (X ++ (B ++ [0x3b])).length ≤ fuel → ∃ st' : State,
      st'.frames = a.frames ∧ st'.loop = a.loop ∧
      Reads (blocks a.width a.height .empty (fuel + 1)
        { canvas := ⟨Array.replicate (a.width * a.height * 4) 0⟩ }) (X ++ (B ++ [0x3b])) st' := by
    intro fuel hf
    let st0 : State := { canvas := ⟨Array.replicate (a.width * a.height * 4) 0⟩ }
    have hready : ∀ lp, lp = a.loop → Ready a 0 { st0 with loop := lp } := fun lp e =>
      ⟨by unfold Before; rw [ite_eq_right (by omega)], by simp [st0], e, rfl, rfl, rfl⟩
    cases hl : a.loop with
    | none =>
      have hX : X = [] := by simp only [X, hl]
      rw [hX] at hf ⊢
      simp at hf
      obtain ⟨st', h1, h2, h3⟩ := hr st0 (fuel + 1) (hready none hl.symm) (by omega)
      exact ⟨st', h1, h2.trans hl, h3⟩
    | some n =>
      have hn : n < 65536 := by have := ha.loop n hl; omega
      have hX : X = (0x21 : UInt8) :: ([(0xff : UInt8)] ++ ([(11 : UInt8)] ++ ("NETSCAPE2.0".toUTF8.data.toList
          ++ [3, 1, n.toUInt8, (n >>> 8).toUInt8, 0]))) := by simp only [X, hl]
      rw [hX] at hf ⊢
      have hlen : B.length + 2 ≤ fuel := by
        simp only [List.length_append, List.length_cons] at hf
        omega
      obtain ⟨st', h1, h2, h3⟩ := hr { st0 with loop := some n } fuel (hready _ hl.symm) (by omega)
      refine ⟨st', h1, h2.trans hl, ?_⟩
      exact reads_bind (l := [0x21]) (reads_byte 0x21) (reads_bind (reads_loopExt st0 n hn) h3)
  have hparse : Reads parse file.data.toList a := by
    rw [hfile]
    have hw := ha.width
    have hh := ha.height
    have hmagic : Reads (take 6) "GIF89a".toUTF8.data.toList "GIF89a".toUTF8 := by
      have := reads_take "GIF89a".toUTF8.data.toList 6 (by decide +kernel) (by decide +kernel)
      simpa using this
    refine reads_bind hmagic ?_
    rw [ite_eq_right (by decide +kernel)]
    refine reads_bind (reads_word' a.width (by omega)) ?_
    refine reads_bind (reads_word' a.height (by omega)) ?_
    refine reads_bind (reads_byte 0) ?_
    refine reads_bind (reads_byte 0) ?_
    refine reads_bind (reads_byte 0) ?_
    have harea : a.width * a.height ≤ maxPixels :=
      Nat.le_trans (Nat.le_mul_of_pos_right _ ha.count) ha.area
    have c : ¬ (a.width == 0 || a.height == 0 || decide (a.width * a.height > maxPixels)) = true := by
      simp; omega
    rw [ite_eq_right c]
    have c2 : ((0 : UInt8).toNat &&& 0x80 != 0) = false := by decide
    simp only [c2, Bool.false_eq_true, ite_false]
    refine reads_bind (l := []) (reads_pure _) ?_
    refine reads_size (f := fun s => show M Animation from do
      let st ← blocks a.width a.height .empty (s + 1)
        { canvas := ⟨Array.replicate (a.width * a.height * 4) 0⟩ }
      if st.frames.isEmpty then throw "画像がない"
      return ({ width := a.width, height := a.height, frames := st.frames, loop := st.loop } : Animation))
      fun s hs => ?_
    obtain ⟨st', h1, h2, h3⟩ := hblocks s hs
    refine reads_bind (l' := []) h3 ?_ |> fun x => by simpa using x
    have hne : ¬ st'.frames = #[] := by
      intro h
      have := ha.count
      rw [h1] at h; rw [h] at this; simp at this
    rw [ite_eq_right hne, h1, h2]
    exact reads_pure _
  unfold decode
  have := hparse file 0 (by simp)
  show (·.1) <$> parse ⟨file, 0⟩ = _
  rw [this]
  rfl

/-- 条件を満たすアニメーションの例（1×1、2 フレーム、2 枚目は透明） -/
def example2 : Animation :=
  { width := 1, height := 1
    frames := #[{ rgba := ⟨#[10, 20, 30, 255]⟩, delay := 5 }, { rgba := ⟨#[0, 0, 0, 0]⟩ }] }

theorem example2_lossless : Lossless example2 := by
  have mem : ∀ f ∈ example2.frames, f = { rgba := ⟨#[10, 20, 30, 255]⟩, delay := 5 } ∨
      f = { rgba := ⟨#[0, 0, 0, 0]⟩ } := by
    intro f hf; simpa [example2] using hf
  have one : ∀ n, n < example2.width → n = 0 := fun n h => by simp [example2] at h; omega
  have one' : ∀ n, n < example2.height → n = 0 := fun n h => by simp [example2] at h; omega
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf; rcases mem f hf with rfl | rfl <;> rfl
  · intro f hf; rcases mem f hf with rfl | rfl <;> decide
  · intro n hn; simp [example2] at hn; omega
  · intro f hf x y hx hy
    rw [one x hx, one' y hy]
    rcases mem f hf with rfl | rfl
    · exact .inl rfl
    · refine .inr fun k hk => ?_
      match k, hk with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
      | 3, _ => rfl
  · intro f hf
    refine ⟨[10 <<< 16 ||| 20 <<< 8 ||| 30], by simp; split <;> omega, fun x y hx hy c hc => ?_⟩
    rw [one x hx, one' y hy] at hc
    rcases mem f hf with rfl | rfl
    · injection hc with hc; simp [← hc]; rfl
    · cases hc

end Hlang.Gif
