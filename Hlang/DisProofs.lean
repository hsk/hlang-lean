import Hlang.Dis

/-!
逆アセンブルしたものは、組み立て直すと必ず元のバイト列に戻る（`assemble_dis`）。

逆の向き（組み立てたものを逆アセンブルすると、元の書き方に戻る）は成り立たない。
`add a,b` のように書き方が違うだけの命令があり、`db` で書いたバイトは命令として読まれるため。

証明は 2 段。
1. 逆アセンブラは「次の 1 バイトを読んで分岐する木」（`Dis.P`）なので、
   すべての分岐をたどって、できた命令を組み立て直すと読んだバイト列になることを、実行して確かめる
   （`check_all`、`native_decide`）。
2. 確かめたのは番地 0 での話なので、ほかの番地でも同じになることを示す。
   番地で機械語が変わるのは相対ジャンプだけで、それは別に扱う。
-/

namespace Hlang.Dis

open Hlang.Asm

/-! ## 木のすべての分岐を調べる -/

/-- すべての分岐の葉で `good` が成り立つか。`bs` はここまでに読んだバイト（新しい順） -/
def check {α : Type} (good : List UInt8 → α → Bool) : P α → List UInt8 → Bool
  | .ret a, bs => good bs.reverse a
  | .fail, _ => true
  | .read k, bs => (List.range 256).all fun b => check good (k (UInt8.ofNat b)) (UInt8.ofNat b :: bs)

theorem check_sound {α : Type} (good : List UInt8 → α → Bool) (t : P α) (bs : List UInt8)
    (h : check good t bs = true) (rd : Nat → Option UInt8) (pc : Nat) (a : α) (n : Nat)
    (hr : t.run rd pc = some (a, n)) :
    ∃ l : List UInt8, l.length = n ∧ (∀ i, i < n → rd (pc + i) = l[i]?) ∧
      good (bs.reverse ++ l) a = true := by
  induction t generalizing bs pc n with
  | ret x =>
    simp only [P.run, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact ⟨[], rfl, fun i hi => absurd hi (Nat.not_lt_zero _), by simpa [check] using h⟩
  | fail => simp [P.run] at hr
  | read k ih =>
    rw [P.run] at hr
    split at hr
    · contradiction
    rename_i b hb
    rw [Option.map_eq_some_iff] at hr
    obtain ⟨⟨a', m⟩, hrun, heq⟩ := hr
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    rw [check, List.all_eq_true] at h
    have hk := h b.toNat (List.mem_range.mpr b.toNat_lt)
    rw [UInt8.ofNat_toNat] at hk
    obtain ⟨l, hl, hrd, hg⟩ := ih b (b :: bs) hk (pc + 1) m hrun
    refine ⟨b :: l, by simp [hl], fun i hi => ?_, by simpa using hg⟩
    cases i with
    | zero => simpa using hb
    | succ i =>
      rw [List.getElem?_cons_succ, ← hrd i (by omega)]
      congr 1
      omega

theorem byte_back (b : UInt8) : (Int64.ofNat b.toNat).toUInt64.toUInt8 = b := by
  have h : ∀ n ∈ List.range 256, (Int64.ofNat n).toUInt64.toUInt8 = UInt8.ofNat n := by
    native_decide
  rw [h _ (List.mem_range.mpr b.toNat_lt), UInt8.ofNat_toNat]

/-! ## 番地 0 で確かめる条件 -/

/-- ラベルを使わず、数だけの式を読む -/
def lit : Expr → M Int64
  | .num n => .ok n
  | _ => .error ""

/-- 逆アセンブラが作る形の引数（式は数だけ） -/
def numArg : Arg → Bool
  | .r _ => true
  | .imm (.num _) => true
  | .mem (.r _) => true
  | .mem (.imm (.num _)) => true
  | .mem (.idx _ (.num _)) => true
  | _ => false

def isDisp (x : Int64) : Bool := (List.range 256).any fun b => sx b == x

/-- 相対ジャンプの引数の形。条件を取るのは `jr` だけで、条件は IX/IY ではない -/
def relArgs (op : String) : List Arg → Bool
  | [.imm (.num x)] => isDisp x
  | [.r c, .imm (.num x)] => op == "jr" && c != "ix" && c != "iy" && isDisp x
  | _ => false

def encodesTo (op : String) (args : List Arg) (bytes : List UInt8) : Bool :=
  match encode lit 0 op args with
  | .ok bs => bs == bytes.map fun b => Int64.ofNat b.toNat
  | .error _ => false

def good (bytes : List UInt8) : Line × St → Bool
  | (.ins op args, _) =>
    decide (1 ≤ bytes.length) && decide (bytes.length ≤ 4) &&
    if relative op then
      bytes.length == 2 && relArgs op args &&
        match relocate (fun d => 2 + d) (.ins op args) with
        | .ins _ args' => encodesTo op args' bytes
        | _ => false
    else decide (args.length ≤ 2) && args.all numArg && encodesTo op args bytes
  | _ => false

/-- すべての命令バイトの組み合わせを調べる -/
theorem check_all : check good (instruction.run {}) [] = true := by native_decide

/-! ## ほかの番地でも同じになる -/

section
variable {v : Expr → M Int64} (hv : ∀ n, v (.num n) = .ok n)
include hv

theorem imm_eq {e : Expr} (h : numArg (.imm e) = true) : v e = lit e := by
  cases e <;> simp_all [numArg, lit]

theorem mem_imm_eq {e : Expr} (h : numArg (.mem (.imm e)) = true) : v e = lit e := by
  cases e <;> simp_all [numArg, lit]

theorem word_eq {e : Expr} (h : v e = lit e) : word v e = word lit e := by
  unfold word; rw [h]

theorem n8_eq {e : Expr} (h : v e = lit e) : Asm.n8 v e = Asm.n8 lit e := by
  unfold Asm.n8; rw [h]

theorem ld_eq (op : String) (args : List Arg) (x y : Arg) (hx : numArg x = true)
    (hy : numArg y = true) : ld v op args x y = ld lit op args x y := by
  unfold ld
  split <;>
    first
    | rfl
    | (rw [word_eq hv (mem_imm_eq hv (by assumption))])
    | (split <;> first
        | rfl
        | (rw [word_eq hv (mem_imm_eq hv (by assumption))])
        | (rw [word_eq hv (imm_eq hv (by assumption))])
        | (rw [n8_eq hv (imm_eq hv (by assumption))]))

theorem alu_eq (op : String) (args : List Arg) (n : Int64) (x : Arg) (hx : numArg x = true) :
    alu v op args n x = alu lit op args n x := by
  unfold alu
  split <;> first
    | rfl
    | (rw [n8_eq hv (imm_eq hv (by assumption))])

theorem oneArg_eq (op : String) (args : List Arg) (x : Arg) (hx : numArg x = true) :
    oneArg v op args x = oneArg lit op args x := by
  have h : ∀ n, alu v op args n x = alu lit op args n x := fun n => alu_eq hv _ _ _ _ hx
  unfold oneArg
  -- 表を引く部分は変数にする。中身を計算しようとすると、とても時間がかかる
  generalize aluIndex op = a
  generalize rotIndex op = b
  generalize Asm.r8 x = c
  revert h
  generalize alu v op args = f
  generalize alu lit op args = g
  intro h
  cases a with
  | some n => exact h n
  | none => cases b <;> cases c <;> rfl

theorem bitOp_eq (op : String) (args : List Arg) (base : Int64) (n : Int64) (x : Arg) :
    bitOp v op args base (.num n) x = bitOp lit op args base (.num n) x := by
  unfold bitOp; rw [hv]; rfl

theorem encode1_eq (pc : Int64) (op : String) (args : List Arg) (x : Arg)
    (hop : relative op = false) (hx : numArg x = true) :
    encode1 v pc op args x = encode1 lit 0 op args x := by
  unfold encode1
  split
  all_goals first
    | (simp [relative] at hop; done)
    | (rw [word_eq hv (imm_eq hv hx)])
    | (rw [imm_eq hv hx])
    | exact oneArg_eq hv _ _ _ hx
    | rfl

theorem encode2_eq (pc : Int64) (op : String) (args : List Arg) (x y : Arg)
    (hop : relative op = false) (hx : numArg x = true) (hy : numArg y = true) :
    encode2 v pc op args x y = encode2 lit 0 op args x y := by
  unfold encode2
  split
  all_goals first
    | (simp [relative] at hop; done)
    | exact ld_eq hv _ _ _ _ hx hy
    | (rw [word_eq hv (imm_eq hv hy)])
    | (rw [n8_eq hv (mem_imm_eq hv hy)])
    | (rw [n8_eq hv (mem_imm_eq hv hx)])
    | (generalize aluIndex op = a
       simp only [alu_eq hv _ _ _ _ hy])
    | (revert hx
       cases ‹Expr› <;> intro hx <;> first
         | exact bitOp_eq hv _ _ _ _ _
         | simp [numArg] at hx)
    | rfl

theorem encodeHL_eq (pc : Int64) (op : String) (args : List Arg) (hop : relative op = false)
    (ha : args.all numArg = true) : encodeHL v pc op args = encodeHL lit 0 op args := by
  unfold encodeHL
  match args, ha with
  | [], _ => rfl
  | [x], h => exact encode1_eq hv pc op [x] x hop (by simpa using h)
  | [x, y], h =>
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
    exact encode2_eq hv pc op [x, y] x y hop h.1 h.2
  | _ :: _ :: _ :: _, _ => rfl

theorem indexArg_eq (op : String) (args : List Arg) (ix : Index) (a : Arg)
    (ha : numArg a = true) : indexArg v op args ix a = indexArg lit op args ix a := by
  unfold indexArg
  cases a with
  | mem m =>
    cases m with
    | idx r e =>
      cases e with
      | num n => simp only [hv, lit]
      | _ => simp [numArg] at ha
    | _ => rfl
  | _ => rfl

theorem readIndex_eq (op : String) (args l : List Arg) (ix : Index)
    (hl : l.all numArg = true) :
    readIndex v op args l ix = readIndex lit op args l ix := by
  induction l generalizing ix with
  | nil => rfl
  | cons a rest ih =>
    rw [List.all_cons, Bool.and_eq_true] at hl
    have hrest : ∀ ix, readIndex v op args rest ix = readIndex lit op args rest ix :=
      fun ix => ih ix hl.2
    unfold readIndex
    simp only [indexArg_eq hv op args ix a hl.1, hrest]

omit hv in
/-- 読み替えのあとのオペランドも数だけ -/
theorem indexArg_num (op : String) (args : List Arg) (ix ix' : Index) (a b : Arg)
    (ha : numArg a = true) (h : indexArg lit op args ix a = .ok (ix', b)) : numArg b = true := by
  unfold indexArg at h
  revert h
  repeat' split
  all_goals intro h
  all_goals
    simp only [bind, Except.bind, pure, Except.pure] at h
    repeat' split at h
  all_goals first
    | contradiction
    | (simp only [Except.ok.injEq, Prod.mk.injEq] at h
       obtain ⟨_, rfl⟩ := h
       first | exact ha | rfl)

omit hv in
/-- 読み替えのあとのオペランドも数だけで、個数は変わらない -/
theorem readIndex_args (op : String) (args l out : List Arg) (ix ix' : Index)
    (hl : l.all numArg = true) (h : readIndex lit op args l ix = .ok (ix', out)) :
    out.all numArg = true ∧ out.length = l.length := by
  induction l generalizing ix ix' out with
  | nil =>
    simp only [readIndex, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  | cons a rest ih =>
    rw [List.all_cons, Bool.and_eq_true] at hl
    rw [readIndex] at h
    cases h1 : indexArg lit op args ix a with
    | error e => rw [h1] at h; simp [bind, Except.bind] at h
    | ok first =>
      obtain ⟨ix1, b⟩ := first
      rw [h1] at h
      simp only [bind, Except.bind] at h
      cases h2 : readIndex lit op args rest ix1 with
      | error e => rw [h2] at h; simp at h
      | ok tail =>
        obtain ⟨ix2, out2⟩ := tail
        rw [h2] at h
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl⟩ := h
        have t := ih out2 ix1 ix2 hl.2 h2
        have hb := indexArg_num op args ix ix1 a b hl.1 h1
        exact ⟨by simp [hb, t.1], by simp [t.2]⟩

end

/-- 相対ジャンプでない命令は、番地が違っても同じ機械語になる -/
theorem encode_eq {v : Expr → M Int64} (hv : ∀ n, v (.num n) = .ok n) (pc : Int64) (op : String)
    (args : List Arg) (hop : relative op = false) (ha : args.all numArg = true) :
    encode v pc op args = encode lit 0 op args := by
  have hl : ∀ n, lit (.num n) = .ok n := fun _ => rfl
  unfold encode
  rw [readIndex_eq hv op args args {} ha]
  cases h : readIndex lit op args args {} with
  | error e => rfl
  | ok r =>
    obtain ⟨ix, out⟩ := r
    have t := readIndex_args op args args out {} ix ha h
    simp only [bind, Except.bind]
    rw [encodeHL_eq hv pc op out hop t.1]

/-! ## 相対ジャンプ -/

/-- 行き先を番地に直しても、アセンブラが計算する距離は元の 1 バイトに戻る（全番地、全距離） -/
theorem wrap_all : ∀ pc ∈ List.range 65536, ∀ b ∈ List.range 256,
    wrap (((Int64.ofNat (pc + 2) + sx b) &&& 0xffff) - Int64.ofNat pc - 2) = sx b := by
  native_decide

theorem disp_range : ∀ b ∈ List.range 256, ¬ (sx b < -128 || sx b > 127) = true := by
  native_decide

theorem disp_zero : ∀ b ∈ List.range 256, wrap (2 + sx b - 0 - 2) = sx b := by native_decide

theorem rel_ok (v : Expr → M Int64) (pc t x : Int64) (op : String) (args : List Arg)
    (hv : ∀ n, v (.num n) = .ok n) (b : Nat) (hb : b ∈ List.range 256) (hx : sx b = x)
    (hw : wrap (t - pc - 2) = x) : Asm.rel v pc op args (.num t) = .ok (x &&& 0xff) := by
  have hr := disp_range b hb
  rw [hx] at hr
  unfold Asm.rel
  simp only [hv, bind, Except.bind, hw]
  rw [if_neg hr]
  rfl

/-- 相対ジャンプの往復: 番地 0 で組み立てられるなら、番地 `pc` でも同じ機械語になる -/
theorem encode_relative {v : Expr → M Int64} (hv : ∀ n, v (.num n) = .ok n) (pc : Nat)
    (hpc : pc < 65536) (op : String) (hop : relative op = true) (args : List Arg)
    (hargs : relArgs op args = true) (bs : List Int64)
    (h : ∀ args', (relocate (fun d => 2 + d) (.ins op args)) = .ins op args' →
      encode lit 0 op args' = .ok bs) :
    ∀ args', (relocate (fun d => (Int64.ofNat (pc + 2) + d) &&& 0xffff) (.ins op args))
        = .ins op args' →
      encode v (Int64.ofNat pc) op args' = .ok bs := by
  intro args' ha
  have hl : ∀ n, lit (.num n) = .ok n := fun _ => rfl
  have h' := h _ (show relocate (fun d => 2 + d) (.ins op args) = .ins op _ from rfl)
  simp only [relocate, Line.ins.injEq, true_and, hop, ite_true] at ha h'
  subst ha
  revert hargs h'
  unfold relArgs
  split
  · rename_i x
    intro hx h'
    rw [isDisp, List.any_eq_true] at hx
    obtain ⟨b, hb, e⟩ := hx
    rw [beq_iff_eq] at e
    have r1 := fun op args => rel_ok v (Int64.ofNat pc) _ x op args hv b hb e
      (e ▸ wrap_all pc (List.mem_range.mpr hpc) b hb)
    have r2 := fun op args => rel_ok lit 0 _ x op args hl b hb e (e ▸ disp_zero b hb)
    simp only [List.map_cons, List.map_nil] at h' ⊢
    rw [← h']
    simp only [relative, Bool.or_eq_true, beq_iff_eq] at hop
    rcases hop with rfl | rfl
    all_goals
      simp only [encode, readIndex, indexArg, bind, Except.bind, pure, Except.pure, encodeHL,
        encode1, r1, r2]
  · rename_i c x
    intro hx h'
    simp only [Bool.and_eq_true] at hx
    obtain ⟨⟨⟨cop, c1⟩, c2⟩, hx⟩ := hx
    rw [beq_iff_eq] at cop
    subst cop
    rw [isDisp, List.any_eq_true] at hx
    obtain ⟨b, hb, e⟩ := hx
    rw [beq_iff_eq] at e
    have r1 := fun op args => rel_ok v (Int64.ofNat pc) _ x op args hv b hb e
      (e ▸ wrap_all pc (List.mem_range.mpr hpc) b hb)
    have r2 := fun op args => rel_ok lit 0 _ x op args hl b hb e (e ▸ disp_zero b hb)
    have hc : (c == "ix" || c == "iy") = false := by
      simp only [bne_iff_ne, ne_eq] at c1 c2
      simp [c1, c2]
    simp only [List.map_cons, List.map_nil] at h' ⊢
    simp only [encode, readIndex, indexArg, hc, Bool.false_eq_true, if_false, bind, Except.bind,
      pure, Except.pure, encodeHL, encode2, r1, r2] at h' ⊢
    revert h'
    cases Asm.cc (.r c) with
    | none => intro h'; simp [fail] at h'
    | some y =>
      by_cases hy : y < 4
      · simp only [if_pos hy]; exact id
      · simp only [if_neg hy]; intro h'; simp [fail] at h'
  · intro hx; simp at hx

/-! ## 1 命令の性質 -/

/-- 命令として読めたら、1〜4 バイトを読んでいて、どの番地でも同じバイト列に組み立て直せる -/
theorem dis_spec (rd : Nat → Option UInt8) (pc : Nat) (hpc : pc < 65536) (op : String)
    (args : List Arg) (len : Nat) (h : dis rd pc = (.ins op args, len)) :
    ∃ bytes : List UInt8, bytes.length = len ∧ 1 ≤ len ∧ len ≤ 4 ∧
      (∀ i, i < len → rd (pc + i) = bytes[i]?) ∧
      ∀ v : Expr → M Int64, (∀ n, v (.num n) = .ok n) →
        encode v (Int64.ofNat pc) op args = .ok (bytes.map fun b => Int64.ofNat b.toNat) := by
  unfold dis at h
  split at h
  case h_2 => simp at h
  rename_i line st n hrun
  obtain ⟨bytes, hlen, hrd, hgood⟩ :=
    check_sound good _ [] check_all rd pc (line, st) n hrun
  simp only [List.reverse_nil, List.nil_append] at hgood
  simp only [Prod.mk.injEq] at h
  obtain ⟨hline, rfl⟩ := h
  cases line with
  | ins op0 args0 =>
    simp only [good, Bool.and_eq_true, decide_eq_true_eq] at hgood
    obtain ⟨⟨h1, h4⟩, hbody⟩ := hgood
    have hop : op0 = op := by
      simp only [relocate, Line.ins.injEq] at hline; exact hline.1
    subst hop
    refine ⟨bytes, hlen, hlen ▸ h1, hlen ▸ h4, hrd, fun v hv => ?_⟩
    have enc : ∀ a bs, encodesTo op0 a bs = true →
        encode lit 0 op0 a = .ok (bs.map fun b => Int64.ofNat b.toNat) := by
      intro a bs e
      unfold encodesTo at e
      split at e
      · rename_i bs' he; rw [he, eq_of_beq e]
      · simp at e
    cases hr : relative op0 with
    | false =>
      rw [hr] at hbody
      simp only [Bool.false_eq_true, if_false, Bool.and_eq_true, decide_eq_true_eq] at hbody
      have e : args0 = args := by
        simp only [relocate, hr, Bool.false_eq_true, if_false, Line.ins.injEq, true_and] at hline
        exact hline
      subst e
      rw [encode_eq hv _ _ _ hr hbody.1.2]
      exact enc _ _ hbody.2
    | true =>
      rw [hr] at hbody
      simp only [if_true, Bool.and_eq_true, beq_iff_eq] at hbody
      obtain ⟨⟨h2, hargs⟩, henc⟩ := hbody
      have hn : n = 2 := by omega
      subst hn
      refine encode_relative hv pc hpc op0 hr args0 hargs _ (fun a' e => ?_) args hline
      rw [e] at henc
      exact enc _ _ henc
  | _ => simp [good] at hgood

/-- 結果は、命令か、1 バイトの `db` のどちらか -/
theorem dis_cases (rd : Nat → Option UInt8) (pc : Nat) :
    (∃ op args len, dis rd pc = (.ins op args, len)) ∨
      dis rd pc = (.db [.num (Int64.ofNat ((rd pc).map (·.toNat) |>.getD 0))], 1) := by
  unfold dis
  split
  · rename_i l st n hrun
    obtain ⟨_, _, _, hgood⟩ := check_sound good _ [] check_all rd pc (l, st) n hrun
    cases l <;> simp [good] at hgood
    exact Or.inl ⟨_, _, _, rfl⟩
  · exact Or.inr rfl

/-- どんな結果でも、長さは 1 以上 4 以下（一覧は必ず先へ進む） -/
theorem dis_length (rd : Nat → Option UInt8) (pc : Nat) (hpc : pc < 65536) :
    1 ≤ (dis rd pc).2 ∧ (dis rd pc).2 ≤ 4 := by
  rcases dis_cases rd pc with ⟨op, args, len, h⟩ | h
  · obtain ⟨_, _, h1, h4, _⟩ := dis_spec rd pc hpc op args len h
    rw [h]; exact ⟨h1, h4⟩
  · rw [h]; exact ⟨Nat.le_refl 1, by show (1 : Nat) ≤ 4; omega⟩

/-- 範囲の指定がなければ、各行は `dis` の結果そのもの。一覧（`listing`）の行にも下の定理が当てはまる -/
theorem item_nil (bin : ByteArray) (org pc : Nat) :
    item bin org [] pc = dis (reader bin org) pc := by
  unfold item
  simp only [List.any_nil, Bool.false_eq_true, ite_false]
  rcases dis_cases (reader bin org) pc with ⟨op, args, len, h⟩ | h
  · rw [h]
    have : ∀ l : List Nat, (l.any fun _ => false) = false := by simp
    simp only [this, Bool.false_eq_true, ite_false]
  · rw [h]

/-- 違うバイト列が、同じ番地で同じ命令になることはない -/
theorem dis_injective (rd rd' : Nat → Option UInt8) (pc : Nat) (hpc : pc < 65536) (op : String)
    (args : List Arg) (n m : Nat) (h : dis rd pc = (.ins op args, n))
    (h' : dis rd' pc = (.ins op args, m)) : n = m ∧ ∀ i, i < n → rd (pc + i) = rd' (pc + i) := by
  obtain ⟨a, la, _, _, ra, ea⟩ := dis_spec rd pc hpc op args n h
  obtain ⟨b, lb, _, _, rb, eb⟩ := dis_spec rd' pc hpc op args m h'
  have e := (ea lit (fun _ => rfl)).symm.trans (eb lit (fun _ => rfl))
  rw [Except.ok.injEq] at e
  have inj : Function.Injective fun x : UInt8 => Int64.ofNat x.toNat := by
    intro x y hxy
    have := congrArg (fun z : Int64 => z.toUInt64.toUInt8) hxy
    simpa [byte_back] using this
  have hab : a = b := (List.map_inj_right (fun _ _ => (inj ·))).mp e
  subst hab
  have hnm : n = m := la.symm.trans lb
  exact ⟨hnm, fun i hi => (ra i hi).trans (rb i (hnm ▸ hi)).symm⟩

/-- 読んだ範囲のバイトが同じなら、結果も同じ（その先のバイトは影響しない） -/
theorem run_congr {α : Type} (t : P α) (rd rd' : Nat → Option UInt8) (pc : Nat) (a : α) (n : Nat)
    (h : t.run rd pc = some (a, n)) (e : ∀ i, i < n → rd' (pc + i) = rd (pc + i)) :
    t.run rd' pc = some (a, n) := by
  induction t generalizing pc n with
  | ret x => exact h
  | fail => simp [P.run] at h
  | read k ih =>
    rw [P.run] at h ⊢
    split at h
    · contradiction
    rename_i b hb
    rw [Option.map_eq_some_iff] at h
    obtain ⟨⟨a', m⟩, hrun, heq⟩ := h
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    have e0 : rd' pc = some b := by
      have := e 0 (Nat.succ_pos _); simpa [hb] using this
    rw [e0]
    simp only
    rw [ih b (pc + 1) m hrun (fun i hi => by
      have := e (i + 1) (by omega)
      rwa [show pc + (i + 1) = pc + 1 + i by omega] at this)]
    rfl

theorem dis_local (rd rd' : Nat → Option UInt8) (pc : Nat) (op : String) (args : List Arg)
    (len : Nat) (h : dis rd pc = (.ins op args, len))
    (e : ∀ i, i < len → rd' (pc + i) = rd (pc + i)) : dis rd' pc = (.ins op args, len) := by
  unfold dis at h ⊢
  split at h
  case h_2 => simp at h
  rename_i line st n hrun
  have hn : n = len := (Prod.mk.inj h).2
  subst hn
  rw [run_congr _ rd rd' pc _ _ hrun e]
  exact h

/-! ## バイナリ全体の往復 -/

/-- 番地 `pc` でこの行を組み立てると、バイト列 `l` が足され、ほかは変わらない -/
def Emits (line : Line) (pc : Nat) (l : List UInt8) : Prop :=
  ∀ (final : Bool) (s : Image), s.base + Int64.ofNat s.buf.size = Int64.ofNat pc →
    step final line s = .ok { s with buf := s.buf ++ ⟨l.toArray⟩ }

theorem push_bytes (l : List UInt8) (buf : ByteArray) :
    (l.map fun b => Int64.ofNat b.toNat).foldl (fun b x => b.push x.toUInt64.toUInt8) buf
      = buf ++ ⟨l.toArray⟩ := by
  induction l generalizing buf with
  | nil => apply ByteArray.ext; simp
  | cons x l ih =>
    rw [List.map_cons, List.foldl_cons, ih, byte_back]
    apply ByteArray.ext
    simp [ByteArray.data_push]

theorem emits_ins (pc : Nat) (op : String) (args : List Arg) (l : List UInt8)
    (h : ∀ v : Expr → M Int64, (∀ n, v (.num n) = .ok n) →
      encode v (Int64.ofNat pc) op args = .ok (l.map fun b => Int64.ofNat b.toNat)) :
    Emits (.ins op args) pc l := by
  intro final ⟨base, buf, syms⟩ hpc
  simp only at hpc
  unfold step
  simp only [hpc]
  rw [h _ (fun _ => rfl)]
  simp only [bind, Except.bind, pure, Except.pure, push_bytes]

theorem emits_db (pc : Nat) (l : List UInt8) :
    Emits (.db (l.map fun b => .num (Int64.ofNat b.toNat))) pc l := by
  intro final ⟨base, buf, syms⟩ _
  unfold step
  dsimp only
  have key : ∀ (look : ByteArray → String → M Int64) (at_ : Int64) (buf : ByteArray),
      (l.map fun b => Expr.num (Int64.ofNat b.toNat)).foldlM (init := buf)
        (fun buf e => do
          let x ← eval (look buf) at_ e
          pure (buf.push x.toUInt64.toUInt8)) = .ok (buf ++ ⟨l.toArray⟩) := by
    intro look at_
    induction l with
    | nil =>
      intro buf
      have : buf ++ (⟨[].toArray⟩ : ByteArray) = buf := by apply ByteArray.ext; simp
      rw [this]; rfl
    | cons x l ih =>
      intro buf
      rw [List.map_cons, List.foldlM_cons]
      simp only [eval, bind, Except.bind, pure, Except.pure, byte_back]
      rw [show (buf ++ ⟨(x :: l).toArray⟩) = (buf.push x) ++ ⟨l.toArray⟩ by
        apply ByteArray.ext; simp [ByteArray.data_push]]
      exact ih (buf.push x)
  rw [key]
  rfl

/-- 1 行は、バイナリの続きの部分をそのまま出す。長さは 1 以上で、はみ出さない -/
theorem item_spec (bin : ByteArray) (org : Nat) (data : List (Nat × Nat)) (pc : Nat)
    (hsize : org + bin.size ≤ 65536) (h0 : org ≤ pc) (h1 : pc < org + bin.size) :
    let it := item bin org data pc
    1 ≤ it.2 ∧ pc + it.2 ≤ org + bin.size ∧
      Emits it.1 pc ((bin.data.toList.drop (pc - org)).take it.2) := by
  intro it
  have hL : bin.data.toList.length = bin.size := by simp [ByteArray.size_data]
  have hrd : ∀ a, org ≤ a → reader bin org a = bin.data.toList[a - org]? := by
    intro a ha
    unfold reader
    rw [ite_eq_right (by omega), Array.getElem?_toList]
    by_cases hi : a - org < bin.size
    · rw [getElem?_pos bin (a - org) hi, getElem?_pos bin.data (a - org) hi]
      rfl
    · rw [getElem?_neg bin (a - org) hi, getElem?_neg bin.data (a - org) hi]
  -- k バイトを db で出す場合
  have hdb : ∀ k, pc + k ≤ org + bin.size →
      Emits (.db ((List.range' pc k).map fun a =>
        Expr.num (Int64.ofNat ((reader bin org a).map (·.toNat) |>.getD 0)))) pc
        ((bin.data.toList.drop (pc - org)).take k) := by
    intro k hk
    have e : ((List.range' pc k).map fun a =>
          Expr.num (Int64.ofNat ((reader bin org a).map (·.toNat) |>.getD 0)))
        = ((bin.data.toList.drop (pc - org)).take k).map fun b => .num (Int64.ofNat b.toNat) := by
      apply List.ext_getElem
      · simp only [List.length_map, List.length_range', List.length_take, List.length_drop, hL]
        omega
      · intro i hi _
        simp only [List.length_map, List.length_range'] at hi
        simp only [List.getElem_map, List.getElem_range', Nat.one_mul, List.getElem_take,
          List.getElem_drop]
        rw [hrd _ (by omega), List.getElem?_eq_getElem (by omega)]
        simp only [Option.map_some, Option.getD_some]
        congr 4
        omega
    rw [e]
    exact emits_db _ _
  have one : 1 ≤ 1 ∧ pc + 1 ≤ org + bin.size ∧
      Emits (.db [.num (Int64.ofNat ((reader bin org pc).map (·.toNat) |>.getD 0))]) pc
        ((bin.data.toList.drop (pc - org)).take 1) :=
    ⟨Nat.le_refl 1, by omega, by simpa using hdb 1 (by omega)⟩
  show 1 ≤ (item bin org data pc).2 ∧ pc + (item bin org data pc).2 ≤ org + bin.size ∧
    Emits (item bin org data pc).1 pc _
  simp only [it, item]
  split
  · refine ⟨Nat.le_max_left _ _, by omega, hdb _ (by omega)⟩
  · split
    · rename_i op args len hdis
      split
      · exact one
      · obtain ⟨bytes, hlen, hl1, _, hbytes, henc⟩ :=
          dis_spec (reader bin org) pc (by omega) op args len hdis
        have hin : pc + len ≤ org + bin.size := by
          have := hbytes (len - 1) (by omega)
          rw [hrd _ (by omega), List.getElem?_eq_getElem (l := bytes) (by omega)] at this
          have := (List.getElem?_eq_some_iff.mp this).1
          omega
        have e : bytes = (bin.data.toList.drop (pc - org)).take len := by
          apply List.ext_getElem?
          intro i
          rw [List.getElem?_take]
          split
          · rename_i hi
            rw [← hbytes i hi, hrd _ (by omega), List.getElem?_drop]
            congr 1; omega
          · rw [List.getElem?_eq_none (by omega)]
        exact ⟨hl1, hin, e ▸ emits_ins pc op args bytes henc⟩
    · exact one

/-- `pc` から先の行を組み立てると、バイナリの残りがそのまま出る。長さの合計もちょうど残りの長さ -/
theorem items_spec (bin : ByteArray) (org : Nat) (data : List (Nat × Nat))
    (hsize : org + bin.size ≤ 65536) (pc : Nat) (h0 : org ≤ pc) (h1 : pc ≤ org + bin.size) :
    (∀ (final : Bool) (s : Image), s.base + Int64.ofNat s.buf.size = Int64.ofNat pc →
      ((items bin org data pc).map (·.2.1)).foldlM (fun s l => step final l s) s
        = .ok { s with buf := s.buf ++ ⟨(bin.data.toList.drop (pc - org)).toArray⟩ }) ∧
    ((items bin org data pc).map (·.2.2)).sum = org + bin.size - pc := by
  have hL : bin.data.toList.length = bin.size := by simp [ByteArray.size_data]
  induction h : org + bin.size - pc using Nat.strongRecOn generalizing pc with
  | ind d ih =>
    rw [items]
    by_cases hlt : pc < org + bin.size
    · rw [ite_eq_left hlt]
      obtain ⟨i1, i2, i3⟩ := item_spec bin org data pc hsize h0 hlt
      have hmax : max 1 (item bin org data pc).2 = (item bin org data pc).2 := by omega
      dsimp only
      rw [hmax]
      obtain ⟨r1, r2⟩ := ih (org + bin.size - (pc + (item bin org data pc).2)) (by omega)
        (pc + (item bin org data pc).2) (by omega) i2 rfl
      refine ⟨fun final s hs => ?_, ?_⟩
      · rw [List.map_cons, List.foldlM_cons, i3 final s hs]
        simp only [bind, Except.bind]
        have hlen : ((bin.data.toList.drop (pc - org)).take (item bin org data pc).2).length
            = (item bin org data pc).2 := by
          rw [List.length_take, List.length_drop, hL]; omega
        rw [r1 final _ (by
          have : (s.buf ++ (⟨((bin.data.toList.drop (pc - org)).take
              (item bin org data pc).2).toArray⟩ : ByteArray)).size
              = s.buf.size + (item bin org data pc).2 := by
            rw [ByteArray.size_append]
            congr 1
          rw [this, Int64.ofNat_add, ← Int64.add_assoc, hs, ← Int64.ofNat_add])]
        congr 2
        apply ByteArray.ext
        simp only [ByteArray.data_append, Array.append_assoc, List.append_toArray]
        congr 2
        rw [show pc + (item bin org data pc).2 - org = (pc - org) + (item bin org data pc).2 by
          omega, ← List.drop_drop]
        exact List.take_append_drop _ _
      · rw [List.map_cons, List.sum_cons, r2]
        simp only [hmax]
        omega
    · rw [ite_eq_right hlt]
      refine ⟨fun final s _ => ?_, by simp; omega⟩
      have e : bin.data.toList.drop (pc - org) = [] := List.drop_eq_nil_of_le (by omega)
      have : s.buf ++ (⟨[].toArray⟩ : ByteArray) = s.buf := by apply ByteArray.ext; simp
      rw [e, this]; rfl

/-- **逆アセンブルした行を組み立て直すと、元のバイナリになる。** `db` にする範囲の指定は何でもよい -/
theorem assemble_items (bin : ByteArray) (org : Nat) (data : List (Nat × Nat))
    (hsize : org + bin.size ≤ 65536) :
    assemble ((items bin org data org).map (·.2.1)) (Int64.ofNat org) = .ok (bin, {}) := by
  have key : ∀ final, pass final (Int64.ofNat org) ((items bin org data org).map (·.2.1)) {}
      = .ok (bin, {}) := by
    intro final
    unfold pass
    have h0 : Int64.ofNat org + Int64.ofNat ByteArray.empty.size = Int64.ofNat org := by
      rw [ByteArray.size_empty]; simp
    rw [(items_spec bin org data hsize org (Nat.le_refl _) (by omega)).1 final
      ⟨Int64.ofNat org, ByteArray.empty, {}⟩ h0]
    have : ByteArray.empty ++ (⟨bin.data.toList.toArray⟩ : ByteArray) = bin := by
      apply ByteArray.ext; simp [ByteArray.empty, ByteArray.emptyWithCapacity]; try rfl
    simp only [bind, Except.bind, pure, Except.pure, Nat.sub_self, List.drop_zero, this]
  unfold assemble
  rw [key false]
  simp only [bind, Except.bind]
  exact key true

/-- どのバイトも、ちょうど 1 回ずつどれかの行になる -/
theorem items_cover (bin : ByteArray) (org : Nat) (data : List (Nat × Nat))
    (hsize : org + bin.size ≤ 65536) :
    ((items bin org data org).map (·.2.2)).sum = bin.size := by
  rw [(items_spec bin org data hsize org (Nat.le_refl _) (by omega)).2]; omega

end Hlang.Dis
