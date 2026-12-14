import Hlang.Optimal

/-!
符号表を 1 つ決めたときの、最短になる LZ77 の区切り方。

`Optimal` の固定ハフマンを、任意の符号長の表 `lit`, `dst` にしたもの。違いは次の 3 つ。

* 符号のない記号は使えないので、書けないこともある（答えは `Option`）
* 近い距離の方が安いとは限らないので、すべての距離を比べる
* 長さ 258 は 2 通りに書けるので、長さの記号もすべて比べる

主な定理は、仕様 (`DeflateSpec.Body`) のビット列について述べる。

* `bestBody_correct`: `bestBody` の結果は、ブロックの中身としてデータを表す
* `bestBody_minimal`: 同じ表でデータを表すビット列があれば、`bestBody` はそれ以下の長さで答える
-/

namespace Hlang.Optimal

open Hlang.DeflateSpec
open Hlang.Zlib (natBits num_spec)

/-! ## 符号 -/

/-- 記号 `s` の符号。符号がなければ `none` -/
def code? (lengths : List Nat) (s : Nat) : Option (List Bool) :=
  match lengths[s]? with
  | some l => if 0 < l ∧ l ≤ 15 then some (code lengths s) else none
  | none => none

theorem count_take_lt (l : List Nat) (s x : Nat) (h : l[s]? = some x) :
    (l.take s).count x < l.count x := by
  induction l generalizing s with
  | nil => simp at h
  | cons a l ih =>
    cases s with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h; simp
    | succ s =>
      simp only [List.getElem?_cons_succ] at h
      have := ih s h
      simp only [List.take_succ_cons, List.count_cons]
      omega

theorem code?_word {lengths : List Nat} (v : ValidLengths lengths) {s : Nat} {c : List Bool}
    (h : code? lengths s = some c) : Codeword lengths s c := by
  unfold code? at h
  split at h
  case h_2 => simp at h
  case h_1 l hl =>
    split at h
    case isFalse => simp at h
    case isTrue hb =>
      injection h with h
      subst h
      have h1 := v.2 l hb.1 hb.2
      have h2 := count_take_lt _ _ _ hl
      exact (code_spec _ _ _ hl hb.1 hb.2 (by omega)).1

theorem word_code? {lengths : List Nat} {s : Nat} {c : List Bool} (h : Codeword lengths s c) :
    ∃ c', code? lengths s = some c' ∧ c'.length = c.length := by
  cases h with
  | @mk l low hl h0 h15 hn =>
    refine ⟨code lengths s, by simp [code?, hl, h0, h15], ?_⟩
    rw [List.length_reverse, (num_bound hn).1]
    simp [code, hl, natBits]

/-! ## 1 歩の候補 -/

/-- 1 歩: (書くビット列, 進むバイト数) -/
abbrev Move := List Bool × Nat

/-- 長さ `len`、距離 `dist` の参照を、長さの記号 `257 + k` で書く -/
def copyMove (lit dst : List Nat) (len dist k : Nat) : Option Move :=
  if (lenEntry k).1 ≤ len ∧ len - (lenEntry k).1 < 2 ^ (lenEntry k).2 then
    match code? lit (257 + k), code? dst (distIdx dist) with
    | some c, some dc =>
      some (c ++ natBits (len - (lenEntry k).1) (lenEntry k).2 ++ dc ++
        natBits (dist - (distEntry (distIdx dist)).1) (distEntry (distIdx dist)).2, len)
    | _, _ => none
  else none

def litMoves (lit : List Nat) (d : Array UInt8) (i : Nat) : List Move :=
  match d[i]? with
  | some b => (code? lit b.toNat).toList.map (·, 1)
  | none => []

def copyMoves (lit dst : List Nat) (d : Array UInt8) (i : Nat) : List Move :=
  (List.range' 1 (min i 32768)).flatMap fun dist =>
    (List.range' 3 (matchLen d i dist - 2)).flatMap fun len =>
      (List.range 29).filterMap (copyMove lit dst len dist)

def moves (lit dst : List Nat) (d : Array UInt8) (i : Nat) : List Move :=
  litMoves lit d i ++ copyMoves lit dst d i

/-! ## 表 -/

/-- ある位置から終わりまでの最短: (長さ, ビット列)。書けなければ `none` -/
abbrev Best := Option (Nat × List Bool)

def after (rest : List Best) (w : Nat) : Best := rest[w - 1]?.join

def pick (rest : List Best) (best : Best) (m : Move) : Best :=
  match after rest m.2 with
  | none => best
  | some (n, r) =>
    match best with
    | none => some (m.1.length + n, m.1 ++ r)
    | some b => if m.1.length + n < b.1 then some (m.1.length + n, m.1 ++ r) else some b

/-- 後ろ `k` 位置ぶんの表。先頭が位置 `size - k` -/
def bestTable (lit dst : List Nat) (d : Array UInt8) : Nat → List Best
  | 0 => [(code? lit 256).map fun c => (c.length, c)]
  | k + 1 =>
    let rest := bestTable lit dst d k
    (moves lit dst d (d.size - (k + 1))).foldl (pick rest) none :: rest

def best (lit dst : List Nat) (d : Array UInt8) (i : Nat) : Best :=
  (bestTable lit dst d (d.size - i)).head?.join

/-- ブロックの中身（終わりの記号まで）で最短のもの -/
def bestBody (lit dst : List Nat) (d : Array UInt8) : Option (List Bool) :=
  (best lit dst d 0).map (·.2)

/-! ## 表の性質 -/

theorem bestTable_get (lit dst : List Nat) (d : Array UInt8) (k j : Nat) (h : j ≤ k) :
    (bestTable lit dst d k)[j]? = (bestTable lit dst d (k - j)).head? := by
  induction k generalizing j with
  | zero =>
    have : j = 0 := by omega
    subst this; simp [bestTable]
  | succ k ih =>
    cases j with
    | zero => simp [bestTable]
    | succ j =>
      rw [bestTable]
      simp only [List.getElem?_cons_succ]
      rw [ih j (by omega), Nat.add_sub_add_right]

theorem after_table (lit dst : List Nat) (d : Array UInt8) (i w : Nat) (h1 : 1 ≤ w)
    (hw : i + w ≤ d.size) :
    after (bestTable lit dst d (d.size - (i + 1))) w = best lit dst d (i + w) := by
  unfold after best
  rw [bestTable_get lit dst d _ (w - 1) (by omega)]
  have : d.size - (i + 1) - (w - 1) = d.size - (i + w) := by omega
  rw [this]

theorem best_lt (lit dst : List Nat) (d : Array UInt8) (i : Nat) (h : i < d.size) :
    best lit dst d i =
      (moves lit dst d i).foldl (pick (bestTable lit dst d (d.size - (i + 1)))) none := by
  unfold best
  have e : d.size - i = (d.size - (i + 1)) + 1 := by omega
  rw [e, bestTable]
  have e' : d.size - (d.size - (i + 1) + 1) = i := by omega
  simp [e']

theorem best_end (lit dst : List Nat) (d : Array UInt8) :
    best lit dst d d.size = (code? lit 256).map fun c => (c.length, c) := by
  simp [best, bestTable]

/-- 1 つ比べた結果は、前の結果か、その候補 -/
theorem pick_cases (rest : List Best) (b : Best) (m : Move) :
    pick rest b m = b ∨
      ∃ n r, after rest m.2 = some (n, r) ∧ pick rest b m = some (m.1.length + n, m.1 ++ r) := by
  unfold pick
  split
  · exact .inl rfl
  · next n r e =>
    split
    · exact .inr ⟨n, r, e, rfl⟩
    · split
      · exact .inr ⟨n, r, e, rfl⟩
      · exact .inl rfl

/-- 比べた結果は、前の結果より長くならない -/
theorem pick_le (rest : List Best) (m : Move) {b : Nat × List Bool} :
    ∃ x, pick rest (some b) m = some x ∧ x.1 ≤ b.1 := by
  unfold pick
  split
  · exact ⟨b, rfl, Nat.le_refl _⟩
  · dsimp only
    split
    · next h => exact ⟨_, rfl, Nat.le_of_lt h⟩
    · exact ⟨b, rfl, Nat.le_refl _⟩

theorem pick_new (rest : List Best) (b : Best) (m : Move) {n r} (h : after rest m.2 = some (n, r)) :
    ∃ x, pick rest b m = some x ∧ x.1 ≤ m.1.length + n := by
  unfold pick
  rw [h]
  cases b with
  | none => exact ⟨_, rfl, Nat.le_refl _⟩
  | some b =>
    dsimp only
    split
    · exact ⟨_, rfl, Nat.le_refl _⟩
    · next h => exact ⟨b, rfl, Nat.le_of_not_lt h⟩

theorem fold_le (rest : List Best) (ms : List Move) (b : Nat × List Bool) :
    ∃ x, ms.foldl (pick rest) (some b) = some x ∧ x.1 ≤ b.1 := by
  induction ms generalizing b with
  | nil => exact ⟨b, rfl, Nat.le_refl _⟩
  | cons m ms ih =>
    obtain ⟨y, hy, le⟩ := pick_le rest m (b := b)
    obtain ⟨x, hx, le'⟩ := ih y
    exact ⟨x, by rw [List.foldl_cons, hy]; exact hx, Nat.le_trans le' le⟩

theorem fold_min (rest : List Best) (ms : List Move) (init : Best) (m : Move) (hm : m ∈ ms)
    {n r} (h : after rest m.2 = some (n, r)) :
    ∃ x, ms.foldl (pick rest) init = some x ∧ x.1 ≤ m.1.length + n := by
  induction ms generalizing init with
  | nil => simp at hm
  | cons a ms ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hm with rfl | hm
    · obtain ⟨y, hy, le⟩ := pick_new rest init m h
      obtain ⟨x, hx, le'⟩ := fold_le rest ms y
      exact ⟨x, by rw [hy]; exact hx, Nat.le_trans le' le⟩
    · exact ih _ hm

theorem fold_from (rest : List Best) (ms : List Move) (init : Best) (x : Nat × List Bool)
    (h : ms.foldl (pick rest) init = some x) :
    init = some x ∨ ∃ m ∈ ms, ∃ n r, after rest m.2 = some (n, r) ∧
      x = (m.1.length + n, m.1 ++ r) := by
  induction ms generalizing init with
  | nil => exact .inl h
  | cons a ms ih =>
    rcases ih _ h with e | ⟨m, hm, n, r, ha, ex⟩
    · rcases pick_cases rest init a with e' | ⟨n, r, ha, e'⟩
      · exact .inl (e'.symm.trans e)
      · rw [e'] at e
        injection e with e
        exact .inr ⟨a, by simp, n, r, ha, e.symm⟩
    · exact .inr ⟨m, by simp [hm], n, r, ha, ex⟩

/-! ## 候補は正しい -/

theorem lit_lt_256 (b : UInt8) : b.toNat < 256 := b.toNat_lt

/-- 候補の 1 歩は、仕様のブロックの中身を 1 記号ぶん伸ばす -/
theorem move_body {lit dst : List Nat} (vl : ValidLengths lit) (vd : ValidLengths dst)
    (d : Array UInt8) (i : Nat) (hi : i < d.size) (m : Move) (hm : m ∈ moves lit dst d i) :
    1 ≤ m.2 ∧ i + m.2 ≤ d.size ∧
      ∀ bits, Body lit dst bits (d.toList.take (i + m.2)).reverse d.toList.reverse →
        Body lit dst (m.1 ++ bits) (d.toList.take i).reverse d.toList.reverse := by
  rcases List.mem_append.mp hm with hm | hm
  · have e : d[i]? = some d[i] := Array.getElem?_eq_getElem hi
    simp only [litMoves, e, List.mem_map] at hm
    obtain ⟨c, hc, rfl⟩ := hm
    rw [Option.mem_toList] at hc
    refine ⟨Nat.le_refl _, by omega, fun bits body => ?_⟩
    rw [take_succ_rev d.toList i d[i] (by simp [hi])] at body
    refine .literal (lit_lt_256 d[i]) (code?_word vl hc) ?_
    rwa [show d[i].toNat.toUInt8 = d[i] from UInt8.ofNat_toNat]
  · simp only [copyMoves, List.mem_flatMap, List.mem_filterMap, List.mem_range'_1,
      List.mem_range] at hm
    obtain ⟨dist, hd, len, hl, k, hk, hm⟩ := hm
    have ms := mlen_sound d i dist (limit d i) 0 (fun j hj => by omega)
    rw [Nat.zero_add] at ms
    change matchLen d i dist ≤ limit d i ∧ Same d i dist (matchLen d i dist) at ms
    unfold limit at ms
    have h1 : 1 ≤ dist := hd.1
    have h2 : dist ≤ i := by omega
    have hil : i + len ≤ d.size := by omega
    obtain ⟨hdk, db, dx⟩ := dist_write dist (by omega) h1
    unfold copyMove at hm
    split at hm
    case isFalse => simp at hm
    case isTrue hr =>
    split at hm
    case h_2 => simp at hm
    case h_1 c dc hc hdc =>
    injection hm with hm
    subst hm
    refine ⟨by dsimp only; omega, hil, fun bits body => ?_⟩
    have cp := copy_of_same d dist len i h1 h2 hil (fun j hj => ms.2 j (by omega))
    have el : (lenEntry k).1 + (len - (lenEntry k).1) = len := by omega
    have ed : (distEntry (distIdx dist)).1 + (dist - (distEntry (distIdx dist)).1) = dist := by
      omega
    have h := Body.copy (lit := lit) (dist := dst) (s := 257 + k)
      (d := distIdx dist) (base := (lenEntry k).1) (extra := (lenEntry k).2)
      (v := len - (lenEntry k).1) (distBase := (distEntry (distIdx dist)).1)
      (distExtra := (distEntry (distIdx dist)).2)
      (dv := dist - (distEntry (distIdx dist)).1) (out0 := (d.toList.take i).reverse)
      (out1 := (d.toList.take (i + len)).reverse) (out := d.toList.reverse)
      (by omega) (by rw [Nat.add_sub_cancel_left]; exact len_some _ hk) (code?_word vl hc)
      (num_spec _ _ hr.2) (dist_some _ hdk) (code?_word vd hdc) (num_spec _ _ dx)
      (by rw [ed, List.length_reverse, List.length_take, Array.length_toList]; omega)
      (by rw [el, ed]; exact cp) body
    simpa only [List.append_assoc] using h

/-- 表の値は、長さが合っていて、仕様どおりの中身 -/
theorem best_sound {lit dst : List Nat} (vl : ValidLengths lit) (vd : ValidLengths dst)
    (d : Array UInt8) (k i : Nat) (hk : d.size - i = k) (hi : i ≤ d.size) (x : Nat × List Bool)
    (h : best lit dst d i = some x) :
    x.1 = x.2.length ∧ Body lit dst x.2 (d.toList.take i).reverse d.toList.reverse := by
  induction k using Nat.strongRecOn generalizing i x with
  | ind k ih =>
    by_cases e : i = d.size
    · subst e
      rw [best_end, Option.map_eq_some_iff] at h
      obtain ⟨c, hc, rfl⟩ := h
      rw [List.take_of_length_le (by simp)]
      exact ⟨rfl, .stop (code?_word vl hc)⟩
    · have hlt : i < d.size := by omega
      rw [best_lt _ _ _ _ hlt] at h
      rcases fold_from _ _ _ _ h with h | ⟨m, hm, n, r, ha, rfl⟩
      · simp at h
      · obtain ⟨w1, w2, step⟩ := move_body vl vd d i hlt m hm
        rw [after_table _ _ _ _ _ w1 w2] at ha
        obtain ⟨len, body⟩ := ih (d.size - (i + m.2)) (by omega) (i + m.2) rfl w2 (n, r) ha
        dsimp only at len
        exact ⟨by simp [len], step r body⟩

/-! ## どの中身も、表の値以上の長さ -/

theorem best_le {lit dst : List Nat} (d : Array UInt8) {bits out0 out}
    (h : Body lit dst bits out0 out) (e : out = d.toList.reverse) :
    ∃ x, best lit dst d out0.length = some x ∧ x.1 ≤ bits.length := by
  induction h with
  | @stop c out c256 =>
    obtain ⟨c', hc, len⟩ := word_code? c256
    refine ⟨(c'.length, c'), ?_, by dsimp only; omega⟩
    rw [e, List.length_reverse, Array.length_toList, best_end, hc]
    rfl
  | @literal s code bits out0 out hs c b ih =>
    have pre : s.toUInt8 :: out0 <:+ d.toList.reverse := e ▸ body_suffix b
    have p : (s.toUInt8 :: out0).reverse <+: d.toList := by simpa using List.reverse_prefix.mpr pre
    have a : d[out0.length]? = some s.toUInt8 := by
      obtain ⟨t, ht⟩ := p
      rw [← Array.getElem?_toList, ← ht, List.getElem?_append_left (by simp)]; simp
    have hi : out0.length < d.size := (Array.getElem?_eq_some_iff.mp a).1
    have hn : s.toUInt8.toNat = s := by
      rw [show s.toUInt8 = UInt8.ofNat s from rfl, UInt8.toNat_ofNat']; omega
    obtain ⟨c', hc, len⟩ := word_code? c
    have hm : (c', 1) ∈ moves lit dst d out0.length := by
      refine List.mem_append_left _ ?_
      simp [litMoves, a, hn, hc]
    obtain ⟨y, hy, le⟩ := ih e
    rw [List.length_cons] at hy
    have ha : after (bestTable lit dst d (d.size - (out0.length + 1))) 1 = some (y.1, y.2) := by
      rw [after_table _ _ _ _ _ (Nat.le_refl _) (by omega), hy]
    obtain ⟨x, hx, xle⟩ := fold_min _ _ none (c', 1) hm ha
    refine ⟨x, by rw [best_lt _ _ _ _ hi]; exact hx, ?_⟩
    rw [List.length_append]; dsimp only at xle; omega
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
    have di := dist_index _ hdk dv (by rw [e2]; exact yv)
    rw [e1] at L; rw [e2] at D di
    dsimp only at L D di
    have S := same_of_copy d cp (e ▸ body_suffix b) hb
    have len1 := (copy_suffix cp).2
    have i0 : 0 < out0.length := by omega
    have il : out0.length + (base + v) ≤ d.size := S.1
    have lim : base + v ≤ limit d out0.length := by unfold limit; omega
    have ml : base + v ≤ matchLen d out0.length (distBase + dv) :=
      mlen_ge d _ _ (limit d out0.length) 0 (base + v) (by omega) (Nat.zero_le _) S.2
    obtain ⟨c', hc, clen⟩ := word_code? c
    obtain ⟨dc', hdc', dlen⟩ := word_code? cd
    rw [show s = 257 + (s - 257) by omega] at hc
    have hm : (c' ++ natBits v extra ++ dc' ++ natBits dv distExtra, base + v) ∈
        moves lit dst d out0.length := by
      refine List.mem_append_right _ ?_
      simp only [copyMoves, List.mem_flatMap, List.mem_filterMap, List.mem_range'_1,
        List.mem_range]
      refine ⟨distBase + dv, by omega, base + v, by omega, s - 257, hk, ?_⟩
      unfold copyMove
      rw [di, e1, e2]
      dsimp only
      rw [ite_eq_left ⟨by omega, by rw [Nat.add_sub_cancel_left]; exact xv⟩, hc, hdc']
      simp [Nat.add_sub_cancel_left]
    obtain ⟨z, hz, le⟩ := ih e
    rw [len1] at hz
    have ha : after (bestTable lit dst d (d.size - (out0.length + 1))) (base + v) =
        some (z.1, z.2) := by
      rw [after_table _ _ _ _ _ (by omega) il, hz]
    have hi : out0.length < d.size := by omega
    obtain ⟨w, hw, wle⟩ := fold_min _ _ none _ hm ha
    refine ⟨w, by rw [best_lt _ _ _ _ hi]; exact hw, ?_⟩
    simp only [List.length_append, natBits_length] at wle ⊢
    omega

/-! ## まとめ -/

/-- `bestBody` の結果は、その表のブロックの中身として `d` を表す -/
theorem bestBody_correct {lit dst : List Nat} (vl : ValidLengths lit) (vd : ValidLengths dst)
    (d : Array UInt8) (bits : List Bool) (h : bestBody lit dst d = some bits) :
    Body lit dst bits [] d.toList.reverse := by
  unfold bestBody at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨x, hx, rfl⟩ := h
  exact (best_sound vl vd d _ 0 rfl (Nat.zero_le _) x hx).2

/-- 同じ表で `d` を表す中身があれば、`bestBody` はそれ以下の長さで答える -/
theorem bestBody_minimal {lit dst : List Nat} (vl : ValidLengths lit) (vd : ValidLengths dst)
    (d : Array UInt8) (bits : List Bool) (h : Body lit dst bits [] d.toList.reverse) :
    ∃ b, bestBody lit dst d = some b ∧ b.length ≤ bits.length := by
  obtain ⟨x, hx, le⟩ := best_le d h rfl
  rw [List.length_nil] at hx
  have len := (best_sound vl vd d _ 0 rfl (Nat.zero_le _) x hx).1
  exact ⟨x.2, by rw [bestBody, hx]; rfl, by omega⟩

/-! ## 動的ハフマンのブロック 1 個

表を書くビット列 `t` は、同じ表でも何通りもある。ここでは `t` を決まったものとして扱う。
-/

/-- 最後のブロック 1 個だけの、動的ハフマンのビット列。見出し、表、中身に分けたもの -/
structure DynBlock (data : List UInt8) (lit dst : List Nat) (f ty t body : List Bool) : Prop where
  final : Num 1 1 f
  type : Num 2 2 ty
  tables : Tables lit dst t
  litValid : ValidLengths lit
  dstValid : ValidLengths dst
  content : Body lit dst body [] data.reverse

/-- 1. 仕様の動的ハフマンのブロックは、どれも表の部分と中身の部分に分けられる -/
theorem dynBlock_split {data : List UInt8} {f ty rest : List Bool} {pos : Nat}
    (hf : Num 1 1 f) (hty : Num 2 2 ty) (h : Block 2 pos rest [] data.reverse) :
    ∃ lit dst t body, rest = t ++ body ∧ DynBlock data lit dst f ty t body := by
  cases h with
  | @dynamic _ lit dst t body _ _ ht vl vd hb =>
    exact ⟨lit, dst, t, body, rfl, hf, hty, ht, vl, vd, hb⟩

/-- 分けたものは、仕様の `Blocks` になる -/
theorem DynBlock.blocks {data lit dst f ty t body} (h : DynBlock data lit dst f ty t body)
    (pos : Nat) : Blocks pos (f ++ ty ++ (t ++ body)) [] data.reverse :=
  .final h.final h.type (.dynamic h.tables h.litValid h.dstValid h.content)

/-- 2. 同じ表の書き方のまま、中身を `bestBody` にしたものが下界になる。
その下界は、仕様どおりのブロックとして実際に達成できる -/
theorem dynBlock_best {d : Array UInt8} {lit dst f ty t body}
    (h : DynBlock d.toList lit dst f ty t body) :
    ∃ b, bestBody lit dst d = some b ∧ DynBlock d.toList lit dst f ty t b ∧
      3 + t.length + b.length ≤ (f ++ ty ++ (t ++ body)).length := by
  obtain ⟨b, hb, le⟩ := bestBody_minimal h.litValid h.dstValid d body h.content
  refine ⟨b, hb, { h with content := bestBody_correct h.litValid h.dstValid d b hb }, ?_⟩
  simp only [List.length_append, (num_bound h.final).1, (num_bound h.type).1]
  omega

end Hlang.Optimal
