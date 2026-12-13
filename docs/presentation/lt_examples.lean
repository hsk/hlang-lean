/-! ライトニングトークに出す例。`lake env lean docs/presentation/lt_examples.lean` で確かめる -/

-- 述語: 自然数を受け取って、命題を返す
def IsEven (n : Nat) : Prop := ∃ k, n = 2 * k

-- 「ある k がある」は、その k を出して示す
theorem ten_is_even : IsEven 10 := ⟨5, rfl⟩

-- 「すべての n について、より大きい m がある」
theorem exists_bigger : ∀ n : Nat, ∃ m : Nat, n < m :=
  fun n => ⟨n + 1, Nat.lt_succ_self n⟩

theorem even_add (a b : Nat) (ha : IsEven a) (hb : IsEven b) : IsEven (a + b) := by
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := hb
  exact ⟨x + y, by omega⟩

-- 帰納法: 1 から n までの和
def sumTo : Nat → Nat
  | 0 => 0
  | n + 1 => sumTo n + (n + 1)

theorem two_sumTo (n : Nat) : 2 * sumTo n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumTo, Nat.mul_add, ih, ← Nat.add_mul, Nat.mul_comm, Nat.add_comm n 2]
