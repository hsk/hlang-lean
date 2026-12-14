import Hlang.BmpProofs

/-!
BMP の書き出し（`encode`）の手間が、画素数の定数倍に収まること。

手間は「リストの要素を 1 つたどるごとに 1」と数える。`…T` という関数は、元の関数と同じ値と、
その手間の組を返す。自然数の計算などは 1 回が一定の時間とみなし、数えない。

* `encodeT_value`: 値は `encode` と同じ
* `encodeT_cost`: 手間は `300100 × 画素数 + 50000` 以下
-/

namespace Hlang.Bmp

/-! ## 数えるリスト操作 -/

def takeT {α} : Nat → List α → List α × Nat
  | 0, _ => ([], 1)
  | _, [] => ([], 1)
  | n + 1, a :: l => (a :: (takeT n l).1, (takeT n l).2 + 1)

def takeWhileT {α} (p : α → Bool) : List α → List α × Nat
  | [] => ([], 1)
  | a :: l => if p a then (a :: (takeWhileT p l).1, (takeWhileT p l).2 + 1) else ([], 1)

def lengthT {α} : List α → Nat × Nat
  | [] => (0, 1)
  | _ :: l => ((lengthT l).1 + 1, (lengthT l).2 + 1)

def rangeT (s : Nat) : Nat → List Nat × Nat
  | 0 => ([], 1)
  | n + 1 => (s :: (rangeT (s + 1) n).1, (rangeT (s + 1) n).2 + 1)

def mapT {α β} (f : α → β) : List α → List β × Nat
  | [] => ([], 1)
  | a :: l => (f a :: (mapT f l).1, (mapT f l).2 + 1)

def appendT {α} : List α → List α → List α × Nat
  | [], r => (r, 1)
  | a :: l, r => (a :: (appendT l r).1, (appendT l r).2 + 1)

def replicateT {α} (x : α) : Nat → List α × Nat
  | 0 => ([], 1)
  | n + 1 => (x :: (replicateT x n).1, (replicateT x n).2 + 1)

def getT {α} : List α → Nat → Option α × Nat
  | [], _ => (none, 1)
  | a :: _, 0 => (some a, 1)
  | _ :: l, i + 1 => ((getT l i).1, (getT l i).2 + 1)

def reverseT {α} : List α → List α → List α × Nat
  | [], acc => (acc, 1)
  | a :: l, acc => ((reverseT l (a :: acc)).1, (reverseT l (a :: acc)).2 + 1)

def flatMapT {α β} (f : α → List β × Nat) : List α → List β × Nat
  | [] => ([], 1)
  | a :: l =>
    let b := f a
    let r := flatMapT f l
    let c := appendT b.1 r.1
    (c.1, b.2 + r.2 + c.2 + 1)

theorem takeT_spec {α} (n : Nat) (l : List α) :
    (takeT n l).1 = l.take n ∧ (takeT n l).2 ≤ n + 1 := by
  induction l generalizing n with
  | nil => cases n <;> simp [takeT]
  | cons a l ih =>
    cases n with
    | zero => simp [takeT]
    | succ n => have := ih n; simp [takeT, this.1]; omega

theorem takeWhileT_spec {α} (p : α → Bool) (l : List α) :
    (takeWhileT p l).1 = l.takeWhile p ∧ (takeWhileT p l).2 ≤ l.length + 1 := by
  induction l with
  | nil => simp [takeWhileT]
  | cons a l ih =>
    by_cases h : p a = true
    · simp [takeWhileT, h, ih.1]; omega
    · simp [takeWhileT, h]

theorem lengthT_spec {α} (l : List α) : (lengthT l).1 = l.length ∧ (lengthT l).2 = l.length + 1 := by
  induction l with
  | nil => simp [lengthT]
  | cons a l ih => simp [lengthT, ih.1, ih.2]

theorem rangeT_spec (s n : Nat) : (rangeT s n).1 = List.range' s n ∧ (rangeT s n).2 = n + 1 := by
  induction n generalizing s with
  | zero => simp [rangeT]
  | succ n ih => simp [rangeT, (ih (s + 1)).1, (ih (s + 1)).2, List.range'_succ]

theorem mapT_spec {α β} (f : α → β) (l : List α) :
    (mapT f l).1 = l.map f ∧ (mapT f l).2 = l.length + 1 := by
  induction l with
  | nil => simp [mapT]
  | cons a l ih => simp [mapT, ih.1, ih.2]

theorem appendT_spec {α} (l r : List α) :
    (appendT l r).1 = l ++ r ∧ (appendT l r).2 = l.length + 1 := by
  induction l with
  | nil => simp [appendT]
  | cons a l ih => simp [appendT, ih.1, ih.2]

theorem replicateT_spec {α} (x : α) (n : Nat) :
    (replicateT x n).1 = List.replicate n x ∧ (replicateT x n).2 = n + 1 := by
  induction n with
  | zero => simp [replicateT]
  | succ n ih => simp [replicateT, ih.1, ih.2, List.replicate_succ]

theorem getT_spec {α} (l : List α) (i : Nat) : (getT l i).1 = l[i]? ∧ (getT l i).2 ≤ i + 1 := by
  induction l generalizing i with
  | nil => simp [getT]
  | cons a l ih =>
    cases i with
    | zero => simp [getT]
    | succ i => have := ih i; simp [getT, this.1]; omega

theorem reverseT_spec {α} (l acc : List α) :
    (reverseT l acc).1 = l.reverse ++ acc ∧ (reverseT l acc).2 = l.length + 1 := by
  induction l generalizing acc with
  | nil => simp [reverseT]
  | cons a l ih => simp [reverseT, (ih (a :: acc)).1, (ih (a :: acc)).2]

/-! ## 1 つの位置の手間 -/

def movesT (x : UInt8) (xs : List UInt8) : List Move × Nat :=
  let near := takeT 255 (x :: xs)
  let w := takeWhileT (· == x) near.1
  let same := lengthT w.1
  let len := lengthT near.1
  let r1 := rangeT 1 same.1
  let m1 := mapT (fun n => (⟨2, n, false⟩ : Move)) r1.1
  let r2 := rangeT 3 (len.1 - 2)
  let m2 := mapT (fun n => (⟨absCost n, n, true⟩ : Move)) r2.1
  let all := appendT m1.1 m2.1
  (all.1, near.2 + w.2 + same.2 + len.2 + r1.2 + m1.2 + r2.2 + m2.2 + all.2)

def afterT (rest : List Entry) (w : Nat) : Entry × Nat :=
  let g := getT rest (w - 1)
  (g.1.getD (0, []), g.2)

def betterT (rest : List Entry) (best m : Move) : Move × Nat :=
  let a := afterT rest m.width
  let b := afterT rest best.width
  (if m.cost + a.1.1 < best.cost + b.1.1 then m else best, a.2 + b.2 + 1)

def foldT (rest : List Entry) : List Move → Move → Move × Nat
  | [], best => (best, 1)
  | m :: ms, best =>
    let s := betterT rest best m
    let r := foldT rest ms s.1
    (r.1, s.2 + r.2)

def bytesOfT (x : UInt8) (xs : List UInt8) (m : Move) : List UInt8 × Nat :=
  if m.absolute then
    let t := takeT m.width (x :: xs)
    let p := replicateT (0 : UInt8) (m.width % 2)
    let a := appendT t.1 p.1
    (0 :: m.width.toUInt8 :: a.1, t.2 + p.2 + a.2)
  else ([m.width.toUInt8, x], 1)

def stepT (x : UInt8) (xs : List UInt8) (rest : List Entry) : Entry × Nat :=
  let ms := movesT x xs
  let m := foldT rest ms.1 ⟨2, 1, false⟩
  let a := afterT rest m.1.width
  let b := afterT rest m.1.width
  let bs := bytesOfT x xs m.1
  let out := appendT bs.1 b.1.2
  ((m.1.cost + a.1.1, out.1), ms.2 + m.2 + a.2 + b.2 + bs.2 + out.2)

def tableT : List UInt8 → List Entry × Nat
  | [] => ([(0, [])], 1)
  | x :: xs =>
    let rest := tableT xs
    let s := stepT x xs rest.1
    (s.1 :: rest.1, rest.2 + s.2)

theorem movesT_spec (x : UInt8) (xs : List UInt8) :
    (movesT x xs).1 = moves x xs ∧ (movesT x xs).2 ≤ 2400 := by
  have t := takeT_spec 255 (x :: xs)
  have hn : ((x :: xs).take 255).length ≤ 255 := by simp; omega
  have hw := (List.takeWhile_sublist (l := (x :: xs).take 255) (· == x)).length_le
  have w := takeWhileT_spec (· == x) ((x :: xs).take 255)
  unfold movesT moves
  dsimp only
  simp only [t.1, w.1, (lengthT_spec _).1, (rangeT_spec _ _).1, (mapT_spec _ _).1,
    (appendT_spec _ _).1, (lengthT_spec _).2, (rangeT_spec _ _).2, (mapT_spec _ _).2,
    (appendT_spec _ _).2, List.length_map, List.length_range', true_and]
  have := t.2
  have := w.2
  omega

theorem afterT_spec (rest : List Entry) (w : Nat) (h : w ≤ 255) (h1 : 1 ≤ w) :
    (afterT rest w).1 = after rest w ∧ (afterT rest w).2 ≤ 255 := by
  have := getT_spec rest (w - 1)
  refine ⟨by simp [afterT, after, this.1], ?_⟩
  unfold afterT
  dsimp only
  omega

/-- 命令の幅は 1〜255 -/
def Small (m : Move) : Prop := 1 ≤ m.width ∧ m.width ≤ 255

theorem moves_small (x : UInt8) (xs : List UInt8) : ∀ m ∈ moves x xs, Small m := by
  intro m hm
  have pos := (moves_good x xs m hm).pos
  have hn : ((x :: xs).take 255).length ≤ 255 := by simp; omega
  have hw := (List.takeWhile_sublist (l := (x :: xs).take 255) (· == x)).length_le
  refine ⟨pos, ?_⟩
  unfold moves at hm
  rcases List.mem_append.mp hm with hm | hm
  all_goals
    obtain ⟨n, hn', rfl⟩ := List.mem_map.mp hm
    rw [List.mem_range'_1] at hn'
    dsimp only
    omega

theorem foldT_spec (rest : List Entry) (ms : List Move) (best : Move)
    (h : ∀ m ∈ ms, Small m) (hb : Small best) :
    (foldT rest ms best).1 = ms.foldl (better rest) best ∧
      (foldT rest ms best).2 ≤ 511 * ms.length + 1 ∧ Small (foldT rest ms best).1 := by
  induction ms generalizing best with
  | nil => exact ⟨rfl, by simp [foldT], hb⟩
  | cons m ms ih =>
    have hm := h m (by simp)
    have a := afterT_spec rest m.width hm.2 hm.1
    have b := afterT_spec rest best.width hb.2 hb.1
    have val : (betterT rest best m).1 = better rest best m := by
      simp only [betterT, better, a.1, b.1]
    have cost : (betterT rest best m).2 ≤ 511 := by
      have := a.2
      have := b.2
      unfold betterT; dsimp only; omega
    have small : Small (better rest best m) := by
      unfold better; split
      · exact hm
      · exact hb
    obtain ⟨v, c, s⟩ := ih (better rest best m) (fun x hx => h x (by simp [hx])) small
    unfold foldT
    dsimp only
    rw [val]
    exact ⟨by rw [List.foldl_cons]; exact v, by rw [List.length_cons]; omega, s⟩

theorem bytesOfT_spec (x : UInt8) (xs : List UInt8) (m : Move) (h : Small m) :
    (bytesOfT x xs m).1 = bytesOf x xs m ∧ (bytesOfT x xs m).2 ≤ 600 ∧
      (bytesOf x xs m).length ≤ 258 := by
  have t := takeT_spec m.width (x :: xs)
  have hl : ((x :: xs).take m.width).length ≤ m.width := by simp; omega
  have := h.2
  unfold bytesOfT bytesOf
  split
  · dsimp only
    refine ⟨by rw [(appendT_spec _ _).1, t.1, (replicateT_spec _ _).1], ?_, ?_⟩
    · rw [(appendT_spec _ _).2, t.1, (replicateT_spec _ _).2]
      have := t.2
      omega
    · simp only [List.length_cons, List.length_append, List.length_replicate]; omega
  · exact ⟨rfl, by dsimp only; omega, by simp⟩

theorem stepT_spec (x : UInt8) (xs : List UInt8) (rest : List Entry) :
    (stepT x xs rest).1 = step x xs rest ∧ (stepT x xs rest).2 ≤ 270000 := by
  have ms := movesT_spec x xs
  have f := foldT_spec rest (moves x xs) ⟨2, 1, false⟩ (moves_small x xs) ⟨by simp, by simp⟩
  have small := f.2.2
  rw [f.1] at small
  have a := afterT_spec rest _ small.2 small.1
  have bs := bytesOfT_spec x xs _ small
  have len := moves_length x xs
  have c := f.2.1
  have := ms.2
  have := a.2
  have := bs.2.1
  have := bs.2.2
  unfold stepT step
  dsimp only
  simp only [ms.1, f.1, a.1, bs.1, (appendT_spec _ _).1, (appendT_spec _ _).2, true_and]
  omega

theorem tableT_spec (row : List UInt8) :
    (tableT row).1 = table row ∧ (tableT row).2 ≤ 270000 * row.length + 1 := by
  induction row with
  | nil => exact ⟨rfl, by simp [tableT]⟩
  | cons x xs ih =>
    have s := stepT_spec x xs (table xs)
    have := s.2
    have := ih.2
    unfold tableT table
    dsimp only
    rw [ih.1]
    exact ⟨by rw [s.1], by rw [List.length_cons]; omega⟩

/-! ## 全体 -/

def encodeLineT (row : List UInt8) : List UInt8 × Nat :=
  let t := tableT row
  ((t.1.head?.getD (0, [])).2, t.2 + 1)

def encodeRleT : List (List UInt8) → List UInt8 × Nat
  | [] => ([0, 1], 1)
  | [row] =>
    let l := encodeLineT row
    let a := appendT l.1 [0, 1]
    (a.1, l.2 + a.2)
  | row :: rows =>
    let l := encodeLineT row
    let r := encodeRleT rows
    let a := appendT l.1 (0 :: 0 :: r.1)
    (a.1, l.2 + r.2 + a.2)

def encodeRawT (w : Nat) (rows : List (List UInt8)) : List UInt8 × Nat :=
  flatMapT (fun row =>
    let p := replicateT (0 : UInt8) (stride w - w)
    let a := appendT row p.1
    (a.1, p.2 + a.2)) rows

def paletteT (p : List Color) : List UInt8 × Nat :=
  flatMapT (fun c => ([c.b, c.g, c.r, 0], 1)) p

/-- 先頭から順につなぐ -/
def joinT {α} : List α → List (List α) → List α × Nat
  | acc, [] => (acc, 1)
  | acc, x :: xs =>
    let a := appendT acc x
    let r := joinT a.1 xs
    (r.1, a.2 + r.2)

def fileT (img : Image) (compression : Nat) (data : List UInt8) : List UInt8 × Nat :=
  let n := lengthT img.palette
  let d := lengthT data
  let d' := lengthT data
  let p := paletteT img.palette
  let offset := 54 + 4 * n.1
  let f := joinT [] [[0x42, 0x4d], le32 (offset + d.1), le32 0, le32 offset, le32 40,
    le32 img.width, le32 img.height, le16 1, le16 8, le32 compression, le32 d'.1, le32 0, le32 0,
    le32 n.1, le32 0, p.1, data]
  (f.1, n.2 + d.2 + d'.2 + p.2 + f.2)

def encodeT (img : Image) : List UInt8 × Nat :=
  let rows := reverseT img.rows []
  let raw := encodeRawT img.width rows.1
  let rle := encodeRleT rows.1
  let a := lengthT rle.1
  let b := lengthT raw.1
  let f := if a.1 < b.1 then fileT img 1 rle.1 else fileT img 0 raw.1
  (f.1, rows.2 + raw.2 + rle.2 + a.2 + b.2 + f.2)

theorem encodeLineT_spec (row : List UInt8) :
    (encodeLineT row).1 = encodeLine row ∧ (encodeLineT row).2 ≤ 270000 * row.length + 2 := by
  have t := tableT_spec row
  have := t.2
  unfold encodeLineT encodeLine
  dsimp only
  exact ⟨by rw [t.1], by omega⟩

theorem encodeRleT_spec (w : Nat) (rows : List (List UInt8)) (h : ∀ row ∈ rows, row.length = w) :
    (encodeRleT rows).1 = encodeRle rows ∧
      (encodeRleT rows).2 ≤ rows.length * (270002 * w + 10) + 1 ∧
      (encodeRle rows).length ≤ rows.length * (2 * w + 2) + 2 := by
  induction rows with
  | nil => simp [encodeRleT, encodeRle]
  | cons row rows ih =>
    have hr := h row (by simp)
    have l := encodeLineT_spec row
    have lb := line_bound row
    have lc := l.2
    rw [hr] at lb lc
    cases rows with
    | nil =>
      unfold encodeRleT encodeRle
      dsimp only
      simp only [l.1, (appendT_spec _ _).1, (appendT_spec _ _).2, List.length_cons,
        List.length_nil, Nat.zero_add, Nat.one_mul, List.length_append, true_and]
      omega
    | cons r rs =>
      obtain ⟨v, c, len⟩ := ih (fun x hx => h x (by simp [hx]))
      unfold encodeRleT encodeRle
      dsimp only
      simp only [l.1, v, (appendT_spec _ _).1, (appendT_spec _ _).2, true_and]
      have grow : ∀ k, (row :: r :: rs).length * k = (r :: rs).length * k + k :=
        fun k => by rw [List.length_cons (a := row), Nat.succ_mul]
      rw [grow, grow, List.length_append, List.length_cons, List.length_cons]
      simp only [List.length_cons] at c len ⊢
      refine ⟨?_, ?_⟩ <;> omega

/-- 各要素の手間と長さが一定以下なら、`flatMap` は要素数に比例する -/
theorem flatMapT_spec {α β} (f : α → List β × Nat) (g : α → List β) (c n : Nat) (l : List α)
    (h : ∀ a ∈ l, (f a).1 = g a ∧ (f a).2 ≤ c ∧ (g a).length ≤ n) :
    (flatMapT f l).1 = l.flatMap g ∧ (flatMapT f l).2 ≤ l.length * (c + n + 2) + 1 := by
  induction l with
  | nil => simp [flatMapT]
  | cons a l ih =>
    obtain ⟨v, k⟩ := ih (fun x hx => h x (by simp [hx]))
    obtain ⟨h1, h2, h3⟩ := h a (by simp)
    unfold flatMapT
    dsimp only
    rw [(appendT_spec _ _).1, (appendT_spec _ _).2, h1, v]
    refine ⟨by simp, ?_⟩
    rw [List.length_cons, Nat.succ_mul]
    omega

theorem encodeRawT_spec (w : Nat) (rows : List (List UInt8)) (h : ∀ row ∈ rows, row.length = w) :
    (encodeRawT w rows).1 = encodeRaw w rows ∧
      (encodeRawT w rows).2 ≤ rows.length * (3 * w + 20) + 1 := by
  have s : stride w ≤ w + 3 := by unfold stride; omega
  have ge := stride_ge w
  have r := flatMapT_spec (fun row : List UInt8 =>
      let p := replicateT (0 : UInt8) (stride w - w)
      let a := appendT row p.1
      (a.1, p.2 + a.2))
    (fun row => row ++ List.replicate (stride w - w) 0) (w + 8) (w + 3) rows (fun row hr => by
      have := h row hr
      dsimp only
      refine ⟨by rw [(appendT_spec _ _).1, (replicateT_spec _ _).1], ?_, ?_⟩
      · rw [(appendT_spec _ _).2, (replicateT_spec _ _).2]; omega
      · rw [List.length_append, List.length_replicate]; omega)
  refine ⟨r.1, Nat.le_trans r.2 ?_⟩
  have := Nat.mul_le_mul_left rows.length (show w + 8 + (w + 3) + 2 ≤ 3 * w + 20 by omega)
  omega

theorem paletteT_spec (p : List Color) :
    (paletteT p).1 = paletteBytes p ∧ (paletteT p).2 ≤ 7 * p.length + 1 := by
  have r := flatMapT_spec (fun c : Color => (([c.b, c.g, c.r, 0] : List UInt8), 1))
    (fun c => [c.b, c.g, c.r, 0]) 1 4 p (fun _ _ => ⟨rfl, Nat.le_refl _, Nat.le_refl _⟩)
  exact ⟨r.1, Nat.le_trans r.2 (by omega)⟩

theorem joinT_spec {α} (xs : List (List α)) (acc : List α) :
    (joinT acc xs).1 = acc ++ xs.flatten ∧
      (joinT acc xs).2 ≤ xs.length * (acc.length + xs.flatten.length + 1) + 1 := by
  induction xs generalizing acc with
  | nil => simp [joinT]
  | cons x xs ih =>
    obtain ⟨v, c⟩ := ih (acc ++ x)
    unfold joinT
    dsimp only
    rw [(appendT_spec _ _).1, (appendT_spec _ _).2]
    refine ⟨by rw [v]; simp, ?_⟩
    have e : (acc ++ x).length + xs.flatten.length = acc.length + (x :: xs).flatten.length := by
      simp; omega
    rw [e] at c
    rw [List.length_cons (a := x), Nat.succ_mul]
    omega

theorem fileT_spec (img : Image) (hp : img.palette.length ≤ 256) (c : Nat) (data : List UInt8) :
    (fileT img c data).1 = file img c data ∧
      (fileT img c data).2 ≤ 20 * data.length + 30000 := by
  have p := paletteT_spec img.palette
  have pl := palette_length img.palette
  have pc := p.2
  have d := lengthT_spec data
  have n := lengthT_spec img.palette
  unfold fileT
  dsimp only
  rw [d.1, d.2, n.1, n.2, p.1]
  generalize hxs : ([[0x42, 0x4d], le32 (54 + 4 * img.palette.length + data.length), le32 0,
    le32 (54 + 4 * img.palette.length), le32 40, le32 img.width, le32 img.height, le16 1, le16 8,
    le32 c, le32 data.length, le32 0, le32 0, le32 img.palette.length, le32 0,
    paletteBytes img.palette, data] : List (List UInt8)) = xs
  have j := joinT_spec xs []
  have len : xs.length = 17 := by rw [← hxs]; rfl
  have flat : xs.flatten.length = 54 + 4 * img.palette.length + data.length := by
    rw [← hxs]
    simp [le32, le16, pl]
    omega
  refine ⟨?_, ?_⟩
  · rw [j.1, ← hxs]
    simp [file]
  · have := j.2
    rw [len, flat] at this
    simp only [List.length_nil] at this
    omega

/-- 数える版の値は、`encode` と同じ -/
theorem encodeT_spec (img : Image) (v : img.Valid) :
    (encodeT img).1 = encode img ∧
      (encodeT img).2 ≤ 300100 * (img.width * img.height) + 50000 := by
  have rows := reverseT_spec img.rows []
  rw [List.append_nil] at rows
  have rw' : ∀ row ∈ img.rows.reverse, row.length = img.width :=
    fun row h => v.width_eq row (List.mem_reverse.mp h)
  have rl : img.rows.reverse.length = img.height := by rw [List.length_reverse, v.height_eq]
  have raw := encodeRawT_spec img.width _ rw'
  have rle := encodeRleT_spec img.width _ rw'
  have rawlen := raw_length img.width _ rw'
  rw [rl] at raw rle rawlen
  have hn : img.height ≤ img.width * img.height := Nat.le_mul_of_pos_left _ v.width_pos
  have s : stride img.width ≤ img.width + 3 := by unfold stride; omega
  have m1 := Nat.mul_le_mul_left img.height s
  rw [Nat.mul_add, Nat.mul_comm img.height img.width] at m1
  have e1 : img.height * (270002 * img.width + 10) =
      270002 * (img.width * img.height) + 10 * img.height := by
    rw [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm img.height img.width,
      Nat.mul_comm img.height 10]
  have e2 : img.height * (3 * img.width + 20) =
      3 * (img.width * img.height) + 20 * img.height := by
    rw [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm img.height img.width,
      Nat.mul_comm img.height 20]
  have e3 : img.height * (2 * img.width + 2) =
      2 * (img.width * img.height) + 2 * img.height := by
    rw [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm img.height img.width,
      Nat.mul_comm img.height 2]
  have c1 := raw.2
  have c2 := rle.2.1
  have l2 := rle.2.2
  rw [e2] at c1
  rw [e1] at c2
  rw [e3] at l2
  have f1 := fileT_spec img v.colors_le 1 (encodeRle img.rows.reverse)
  have f0 := fileT_spec img v.colors_le 0 (encodeRaw img.width img.rows.reverse)
  unfold encodeT encode
  dsimp only
  simp only [rows.1, rows.2, raw.1, rle.1, (lengthT_spec _).1, (lengthT_spec _).2, v.height_eq]
  split
  · refine ⟨f1.1, ?_⟩
    have := f1.2
    omega
  · refine ⟨f0.1, ?_⟩
    have := f0.2
    omega

theorem encodeT_value (img : Image) (v : img.Valid) : (encodeT img).1 = encode img :=
  (encodeT_spec img v).1

/-- 書き出しの手間は、画素数の 1 次式で抑えられる -/
theorem encodeT_cost (img : Image) (v : img.Valid) :
    (encodeT img).2 ≤ 300100 * (img.width * img.height) + 50000 :=
  (encodeT_spec img v).2

end Hlang.Bmp
