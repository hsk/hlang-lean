import Hlang.Zlib

/-!
`Hlang.Zlib` の性質の証明。

1. ビット列: 書いた値は、同じ幅で読むと戻る（`readAll_writeAll`）
2. 固定ハフマン符号: 符号語の後ろに何が続いても、元のシンボルが復号される（`decode_fixedLit` など）。
   そこからプレフィックス性が従う（`fixedLit_prefix_free`）
3. LZ77: `tokenize` の結果を展開すると元のデータに戻る（`expand_tokenize`）

4. 固定ハフマンだけで圧縮したものは、展開すると元に戻る（`decompress_compressFixed`）

ブロックの方式を選ぶ `compress` の往復は、まだ示していない。
-/

namespace Hlang.Zlib

/-! ## ビット列 -/

/-- `v` の下位 `n` ビットを、下位から順に並べる -/
def natBits (v n : Nat) : List Bool := (List.range n).map v.testBit

def byteBits (l : List UInt8) : List Bool := l.flatMap fun b => natBits b.toNat 8

/-- 書き込み側が持っているビット列 -/
def Writer.toBits (w : Writer) : List Bool := byteBits w.out.data.toList ++ natBits w.acc w.n

/-- はみ出したビットがないこと -/
def Writer.Ok (w : Writer) : Prop := w.acc < 2 ^ w.n

@[simp] theorem length_natBits (v n : Nat) : (natBits v n).length = n := by simp [natBits]

theorem natBits_succ (v n : Nat) : natBits v (n + 1) = v.testBit 0 :: natBits (v / 2) n := by
  simp [natBits, List.range_succ_eq_map, Function.comp_def, Nat.testBit_succ]

theorem natBits_add (v a b : Nat) : natBits v (a + b) = natBits v a ++ natBits (v >>> a) b := by
  simp [natBits, List.range_add, Function.comp_def, Nat.testBit_shiftRight]

theorem natBits_mod (v n : Nat) : natBits (v % 2 ^ n) n = natBits v n := by
  apply List.map_congr_left
  intro i hi
  simp [Nat.testBit_mod_two_pow, List.mem_range.mp hi]

theorem byteBits_append (a b : List UInt8) : byteBits (a ++ b) = byteBits a ++ byteBits b := by
  simp [byteBits]

/-! ### 書き込み -/

theorem drain_spec (out : ByteArray) (acc n : Nat) (h : acc < 2 ^ n) :
    (Writer.drain out acc n).toBits = byteBits out.data.toList ++ natBits acc n ∧
    (Writer.drain out acc n).Ok ∧ (Writer.drain out acc n).n = n % 8 := by
  induction out, acc, n using Writer.drain.induct with
  | case1 out acc n h8 ih =>
    have hn : 8 + (n - 8) = n := by omega
    have hlt : acc >>> 8 < 2 ^ (n - 8) := by
      rw [Nat.shiftRight_eq_div_pow]
      apply Nat.div_lt_of_lt_mul
      rwa [← Nat.pow_add, hn]
    obtain ⟨h1, h2, h3⟩ := ih hlt
    rw [Writer.drain, ite_eq_left h8]
    refine ⟨?_, h2, by omega⟩
    rw [h1]
    have hbyte : natBits acc.toUInt8.toNat 8 = natBits acc 8 := natBits_mod acc 8
    have hsplit := natBits_add acc 8 (n - 8)
    rw [hn] at hsplit
    simp [ByteArray.push, byteBits, hsplit]
    exact natBits_mod acc 8
  | case2 out acc n h8 =>
    rw [Writer.drain, ite_eq_right h8]
    exact ⟨rfl, h, by show n = n % 8; omega⟩

theorem put_spec (w : Writer) (v len : Nat) (hw : w.Ok) (hv : v < 2 ^ len) :
    (w.put v len).toBits = w.toBits ++ natBits v len ∧ (w.put v len).Ok ∧
    (w.put v len).n = (w.n + len) % 8 := by
  have hlt : w.acc ||| (v <<< w.n) < 2 ^ (w.n + len) := by
    apply Nat.or_lt_two_pow
    · exact Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.shiftLeft_eq, Nat.add_comm, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right hv (Nat.two_pow_pos _)
  obtain ⟨h1, h2, h3⟩ := drain_spec w.out _ _ hlt
  refine ⟨?_, h2, h3⟩
  have low : natBits (w.acc ||| (v <<< w.n)) w.n = natBits w.acc w.n := by
    apply List.map_congr_left
    intro i hi
    have : ¬ w.n ≤ i := by have := List.mem_range.mp hi; omega
    simp [Nat.testBit_or, Nat.testBit_shiftLeft, this]
  have high : (w.acc ||| (v <<< w.n)) >>> w.n = v := by
    have : w.acc >>> w.n = 0 := by
      rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt hw
    rw [Nat.shiftRight_or_distrib, this, Nat.shiftLeft_shiftRight, Nat.zero_or]
  rw [Writer.put, h1, natBits_add, low, high, Writer.toBits, List.append_assoc]

/-! ### 読み出し -/

def dataBits (d : ByteArray) : List Bool := byteBits d.data.toList

/-- 読み出し位置から先が `l` で始まる -/
def At (s : Bits) (l : List Bool) : Prop := l <+: (dataBits s.data).drop s.pos

theorem getElem?_byteBits (l : List UInt8) (p : Nat) :
    (byteBits l)[p]? = l[p / 8]?.map fun b => b.toNat.testBit (p % 8) := by
  induction l generalizing p with
  | nil => simp [byteBits]
  | cons b l ih =>
    have hc : byteBits (b :: l) = natBits b.toNat 8 ++ byteBits l := by simp [byteBits]
    rw [hc]
    by_cases hp : p < 8
    · have h0 : p / 8 = 0 := by omega
      have hm : p % 8 = p := by omega
      rw [List.getElem?_append_left (by simpa using hp), h0, hm]
      simp [natBits, hp]
    · have hd : p / 8 = (p - 8) / 8 + 1 := by omega
      have hm : p % 8 = (p - 8) % 8 := by omega
      rw [List.getElem?_append_right (by simp; omega), length_natBits, ih, hd, hm]
      simp

theorem bit_spec {s : Bits} {b : Bool} {l : List Bool} (h : At s (b :: l)) :
    bit s = .ok (b.toNat, { s with pos := s.pos + 1 }) ∧ At { s with pos := s.pos + 1 } l := by
  obtain ⟨t, ht⟩ := h
  have hget : (dataBits s.data)[s.pos]? = some b := by
    have := congrArg (·[0]?) ht
    simpa [List.getElem?_drop] using this.symm
  have htail : At { s with pos := s.pos + 1 } l := by
    refine ⟨t, ?_⟩
    show l ++ t = (dataBits s.data).drop (s.pos + 1)
    rw [← List.drop_drop, ← ht]
    simp
  refine ⟨?_, htail⟩
  rw [dataBits, getElem?_byteBits] at hget
  obtain ⟨x, hx, hb⟩ := Option.map_eq_some_iff.mp hget
  have hlt : s.pos / 8 < s.data.size := by
    have := (List.getElem?_eq_some_iff.mp hx).1
    simpa using this
  have hx' : s.data[s.pos / 8]! = x := by
    rw [getElem!_pos s.data (s.pos / 8) hlt]
    rw [Array.getElem?_toList] at hx
    obtain ⟨_, hx⟩ := Array.getElem?_eq_some_iff.mp hx
    exact hx
  unfold bit
  rw [ite_eq_left hlt, hx', ← hb, Nat.toNat_testBit, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]

theorem bits_spec (n v : Nat) (s : Bits) (rest : List Bool) (h : At s (natBits v n ++ rest)) :
    bits n s = .ok (v % 2 ^ n, { s with pos := s.pos + n }) ∧ At { s with pos := s.pos + n } rest := by
  induction n generalizing v s with
  | zero =>
    refine ⟨?_, by simpa [natBits] using h⟩
    show Except.ok (0, s) = _
    simp [Nat.mod_one]
  | succ n ih =>
    rw [natBits_succ, List.cons_append] at h
    obtain ⟨hb, h'⟩ := bit_spec h
    obtain ⟨hr, h''⟩ := ih (v / 2) _ h'
    have hpos : s.pos + 1 + n = s.pos + (n + 1) := by omega
    refine ⟨?_, by simpa [hpos] using h''⟩
    have hval : (v.testBit 0).toNat + 2 * (v / 2 % 2 ^ n) = v % 2 ^ (n + 1) := by
      have h0 : (v.testBit 0).toNat = v % 2 := by rw [Nat.toNat_testBit]; simp
      rw [h0, Nat.pow_succ, Nat.mul_comm (2 ^ n), Nat.mod_mul]
    show (bit >>= fun b => bits n >>= fun r => pure (b + 2 * r)) s = _
    simp only [bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure, hb, hr, hval, hpos]

/-! ### 往復 -/

theorem toBits_empty : ({ out := .empty } : Writer).toBits = [] := rfl

/-- `(値, ビット数)` を順に書く -/
def writeAll (w : Writer) (items : List (Nat × Nat)) : Writer :=
  items.foldl (fun w x => w.put x.1 x.2) w

def readAll : List Nat → M (List Nat)
  | [] => pure []
  | n :: ns => do
    let v ← bits n
    let vs ← readAll ns
    return v :: vs

theorem writeAll_spec (items : List (Nat × Nat)) (w : Writer) (hw : w.Ok)
    (hv : ∀ x ∈ items, x.1 < 2 ^ x.2) :
    (writeAll w items).toBits = w.toBits ++ items.flatMap (fun x => natBits x.1 x.2) ∧
    (writeAll w items).Ok ∧ (w.n < 8 → (writeAll w items).n < 8) := by
  induction items generalizing w with
  | nil => simp [writeAll, hw]
  | cons x xs ih =>
    obtain ⟨h1, h2, h3⟩ := put_spec w x.1 x.2 hw (hv x (by simp))
    obtain ⟨i1, i2, i3⟩ := ih (w.put x.1 x.2) h2 (fun y hy => hv y (by simp [hy]))
    refine ⟨?_, i2, fun _ => i3 (by omega)⟩
    show (writeAll (w.put x.1 x.2) xs).toBits = _
    rw [i1, h1]
    simp

/-- 端数を 0 で埋めると、書いたビット列はすべて `out` に入る -/
theorem align_spec (w : Writer) (hw : w.Ok) (hn : w.n < 8) :
    w.toBits <+: dataBits w.align.out := by
  unfold Writer.align
  by_cases h : w.n = 0
  · simp [h, Writer.toBits, dataBits, natBits]
  · rw [ite_eq_right (by simpa using h)]
    obtain ⟨h1, _, h3⟩ := put_spec w 0 (8 - w.n) hw (Nat.two_pow_pos _)
    have h0 : (w.put 0 (8 - w.n)).n = 0 := by omega
    refine ⟨natBits 0 (8 - w.n), ?_⟩
    rw [← h1]
    simp [Writer.toBits, dataBits, h0, natBits]

theorem readAll_spec (items : List (Nat × Nat)) (s : Bits) (hv : ∀ x ∈ items, x.1 < 2 ^ x.2)
    (h : At s (items.flatMap fun x => natBits x.1 x.2)) :
    ∃ s', readAll (items.map (·.2)) s = .ok (items.map (·.1), s') := by
  induction items generalizing s with
  | nil => exact ⟨s, rfl⟩
  | cons x xs ih =>
    rw [List.flatMap_cons] at h
    obtain ⟨hr, h'⟩ := bits_spec x.2 x.1 s _ h
    rw [Nat.mod_eq_of_lt (hv x (by simp))] at hr
    obtain ⟨s', hs⟩ := ih _ (fun y hy => hv y (by simp [hy])) h'
    refine ⟨s', ?_⟩
    show (bits x.2 >>= fun v => readAll (xs.map (·.2)) >>= fun vs => pure (v :: vs)) s = _
    simp only [bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure, hr, hs, List.map_cons]

/-- 書いた値の列は、同じ幅で読むと戻る -/
theorem readAll_writeAll (items : List (Nat × Nat)) (hv : ∀ x ∈ items, x.1 < 2 ^ x.2) :
    ∃ s', readAll (items.map (·.2)) { data := (writeAll { out := .empty } items).align.out }
      = .ok (items.map (·.1), s') := by
  have h0 : ({ out := .empty } : Writer).Ok := Nat.two_pow_pos 0
  obtain ⟨h1, h2, h3⟩ := writeAll_spec items { out := .empty } h0 hv
  apply readAll_spec items _ hv
  have := align_spec _ h2 (h3 (by decide))
  rw [h1, toBits_empty, List.nil_append] at this
  exact this

/-! ## 固定ハフマン符号 -/

/-- `Huff.walk` を、ビットのリストの上で動かしたもの -/
def pureWalk (h : Huff) : (fuel len code first index : Nat) → List Bool → Option (Nat × List Bool)
  | 0, _, _, _, _, _ => none
  | _ + 1, _, _, _, _, [] => none
  | fuel + 1, len, code, first, index, b :: l =>
    let code := code ||| b.toNat
    let n := h.count[len]!
    if code < first + n then some (h.symbol[index + code - first]!, l)
    else pureWalk h fuel (len + 1) (code <<< 1) ((first + n) <<< 1) (index + n) l

theorem walk_spec (h : Huff) (fuel len code first index : Nat) (l rest ext : List Bool) (sym : Nat)
    (s : Bits) (hp : pureWalk h fuel len code first index l = some (sym, rest))
    (ha : At s (l ++ ext)) :
    h.walk fuel len code first index s
        = .ok (sym, { s with pos := s.pos + (l.length - rest.length) }) ∧
      rest.length ≤ l.length ∧
      At { s with pos := s.pos + (l.length - rest.length) } (rest ++ ext) := by
  induction fuel generalizing len code first index l s with
  | zero => simp [pureWalk] at hp
  | succ fuel ih =>
    cases l with
    | nil => simp [pureWalk] at hp
    | cons b l =>
      obtain ⟨hb, ha'⟩ := bit_spec ha
      rw [pureWalk] at hp
      by_cases hc : code ||| b.toNat < first + h.count[len]!
      · rw [ite_eq_left hc] at hp
        injection hp with hp
        injection hp with h1 h2
        subst h1 h2
        have e : (b :: l).length - l.length = 1 := by simp
        rw [e]
        refine ⟨?_, by simp, ha'⟩
        unfold Huff.walk
        simp only [bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure, hb, ite_eq_left hc]
      · rw [ite_eq_right hc] at hp
        obtain ⟨hw, hle, hr⟩ := ih _ _ _ _ l _ hp ha'
        have e : s.pos + ((b :: l).length - rest.length) = s.pos + 1 + (l.length - rest.length) := by
          simp only [List.length_cons]; omega
        rw [e]
        refine ⟨?_, by simp only [List.length_cons]; omega, hr⟩
        unfold Huff.walk
        simp only [bind, StateT.bind, Except.bind, hb, ite_eq_right hc]
        exact hw

/-- `m` は、ビット列 `l` をちょうど読んで `a` を返す -/
def Reads {α} (m : M α) (l : List Bool) (a : α) : Prop :=
  ∀ (s : Bits) (ext : List Bool), At s (l ++ ext) →
    m s = .ok (a, { s with pos := s.pos + l.length }) ∧ At { s with pos := s.pos + l.length } ext

/-- シンボル `s` の符号語。送る順に並べる -/
def codeword (lengths : Array Nat) (s : Nat) : List Bool :=
  natBits (canonical lengths)[s]! lengths[s]!

/-- 全シンボルについて、符号語がそのシンボルに復号されるかを調べる -/
def checkCode (lengths : Array Nat) : Bool :=
  let h := Huff.build lengths
  let codes := canonical lengths
  (List.range lengths.size).all fun s =>
    pureWalk h 15 1 0 0 0 (natBits codes[s]! lengths[s]!) == some (s, [])

theorem decode_of_check {lengths : Array Nat} (hc : checkCode lengths = true)
    (sym : Nat) (hs : sym < lengths.size) :
    Reads (Huff.build lengths).decode (codeword lengths sym) sym := by
  intro st ext ha
  have := List.all_eq_true.mp hc sym (List.mem_range.mpr hs)
  obtain ⟨h1, _, h3⟩ := walk_spec _ _ _ _ _ _ (codeword lengths sym) [] ext sym st
    (by simpa [codeword] using this) ha
  exact ⟨by simpa [Huff.decode] using h1, by simpa using h3⟩

theorem prefix_free_of_check {lengths : Array Nat} (hc : checkCode lengths = true)
    (s t : Nat) (hs : s < lengths.size) (ht : t < lengths.size)
    (hp : codeword lengths s <+: codeword lengths t) : s = t := by
  obtain ⟨u, hu⟩ := hp
  -- 符号語 t をそのまま並べたバイト列を読む
  let items := [((canonical lengths)[t]! % 2 ^ lengths[t]!, lengths[t]!)]
  have hv : ∀ x ∈ items, x.1 < 2 ^ x.2 := by
    intro x hx
    rw [List.mem_singleton.mp hx]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have h0 : ({ out := .empty } : Writer).Ok := Nat.two_pow_pos 0
  obtain ⟨h1, h2, h3⟩ := writeAll_spec items { out := .empty } h0 hv
  have ha := align_spec _ h2 (h3 (by decide))
  rw [h1, toBits_empty, List.nil_append] at ha
  let st : Bits := { data := (writeAll { out := .empty } items).align.out }
  have hat : At st (codeword lengths t) := by
    simpa [st, items, At, codeword, natBits_mod] using ha
  have d1 := (decode_of_check hc t ht st [] (by simpa using hat)).1
  have d2 := (decode_of_check hc s hs st u (by rwa [hu])).1
  rw [d1] at d2
  injection d2 with d2
  injection d2 with d2 _
  exact d2.symm

theorem check_fixedLit : checkCode fixedLitLengths = true := by native_decide
theorem check_fixedDist : checkCode fixedDistLengths = true := by native_decide

/-- 固定ハフマンのリテラル／長さ符号は、後ろに何が続いても元のシンボルに復号される -/
theorem decode_fixedLit (sym : Nat) (hs : sym < 288) :
    Reads (Huff.build fixedLitLengths).decode (codeword fixedLitLengths sym) sym :=
  decode_of_check check_fixedLit sym (by simpa [fixedLitLengths] using hs)

theorem decode_fixedDist (sym : Nat) (hs : sym < 30) :
    Reads (Huff.build fixedDistLengths).decode (codeword fixedDistLengths sym) sym :=
  decode_of_check check_fixedDist sym (by simpa [fixedDistLengths] using hs)

theorem fixedLit_prefix_free (s t : Nat) (hs : s < 288) (ht : t < 288)
    (hp : codeword fixedLitLengths s <+: codeword fixedLitLengths t) : s = t :=
  prefix_free_of_check check_fixedLit s t (by simpa [fixedLitLengths] using hs)
    (by simpa [fixedLitLengths] using ht) hp

/-! ## LZ77 -/

/-- 先頭 `j` バイトの後ろに 1 バイト足すと、先頭 `j + 1` バイトになる -/
theorem push_extract (data : ByteArray) (j : Nat) (h : j < data.size) :
    (data.extract 0 j).push data[j]! = data.extract 0 (j + 1) := by
  apply ByteArray.ext
  rw [getElem!_pos data j h, ByteArray.data_push, ByteArray.data_extract, ByteArray.data_extract]
  show (data.data.extract 0 j).push data.data[j] = data.data.extract 0 (j + 1)
  simp

/-- `j` から `len` バイトは、`back` バイト前と同じ -/
def Repeats (data : ByteArray) (j back len : Nat) : Prop :=
  ∀ k, k < len → data[j + k]! = data[j + k - back]!

theorem copyBack_spec (data : ByteArray) (back len j : Nat) (hb : 0 < back) (hbj : back ≤ j)
    (hlen : j + len ≤ data.size) (hr : Repeats data j back len) :
    copyBack (data.extract 0 j) back len = data.extract 0 (j + len) := by
  induction len generalizing j with
  | zero => rfl
  | succ len ih =>
    have hsize : (data.extract 0 j).size = j := by simp [ByteArray.size_extract]; omega
    have hget : (data.extract 0 j)[j - back]! = data[j]! := by
      have h1 : j - back < (data.extract 0 j).size := by omega
      have h2 : j - back < data.size := by omega
      have h0 := hr 0 (by omega)
      rw [Nat.add_zero] at h0
      rw [h0, getElem!_pos (data.extract 0 j) (j - back) h1, getElem!_pos data (j - back) h2,
        ByteArray.getElem_extract]
      simp
    rw [copyBack, hsize, hget, push_extract data j (by omega),
      ih (j + 1) (by omega) (by omega)]
    · congr 1; omega
    · intro k hk
      have := hr (k + 1) (by omega)
      rwa [show j + (k + 1) = j + 1 + k by omega] at this

theorem matchLen_spec (data : ByteArray) (i d max l : Nat) (hl : l ≤ max)
    (h : Repeats data i d l) :
    matchLen data i d max l ≤ max ∧ Repeats data i d (matchLen data i d max l) := by
  induction l using matchLen.induct data i d max with
  | case1 l hc ih =>
    rw [matchLen, ite_eq_left hc]
    refine ih (by omega) fun k hk => ?_
    by_cases hk' : k < l
    · exact h k hk'
    · rw [show k = l by omega]; exact hc.2
  | case2 l hc =>
    rw [matchLen, ite_eq_right hc]
    exact ⟨hl, h⟩

/-- 一致 `(長さ, 距離)` が正しい -/
def Good (data : ByteArray) (i max : Nat) (m : Nat × Nat) : Prop :=
  m.1 ≤ max ∧ (m.1 ≠ 0 → 0 < m.2 ∧ m.2 ≤ i ∧ m.2 ≤ 32768) ∧ Repeats data i m.2 m.1

theorem findMatch_spec (data : ByteArray) (prev : Array Nat) (i max fuel cand len back : Nat)
    (h : Good data i max (len, back)) :
    Good data i max (findMatch data prev i max fuel cand len back) := by
  induction fuel generalizing cand len back with
  | zero => exact h
  | succ fuel ih =>
    unfold findMatch
    dsimp only
    split
    · exact h
    · rename_i hc
      apply ih
      have m := matchLen_spec data i (i - (cand - 1)) max 0 (Nat.zero_le _) (fun k hk => by omega)
      split
      · exact ⟨m.1, fun _ => by dsimp only; omega, m.2⟩
      · exact h

def expand (tokens : Array Token) : ByteArray := tokens.foldl expandToken .empty

/-- 展開済みが `out` のとき、トークン `t` が書ける形をしている -/
def TokenOk (out : ByteArray) (t : Token) : Prop :=
  if t.back = 0 then t.len < 256
  else 3 ≤ t.len ∧ t.len ≤ 258 ∧ t.back ≤ 32768 ∧ t.back ≤ out.size

def Valid : ByteArray → List Token → Prop
  | _, [] => True
  | out, t :: ts => TokenOk out t ∧ Valid (expandToken out t) ts

theorem valid_snoc (out : ByteArray) (l : List Token) (t : Token)
    (h : Valid out l) (ht : TokenOk (l.foldl expandToken out) t) : Valid out (l ++ [t]) := by
  induction l generalizing out with
  | nil => exact ⟨ht, trivial⟩
  | cons x xs ih => exact ⟨h.1, ih _ h.2 ht⟩

/-- `i` 番目まで処理した時点で、トークン列は先頭 `i + skip` バイトを表す -/
def Inv (data : ByteArray) (i : Nat) (st : Lz) : Prop :=
  i + st.skip ≤ data.size ∧ expand st.tokens = data.extract 0 (i + st.skip) ∧
    Valid .empty st.tokens.toList

theorem lzStep_inv (data : ByteArray) (i : Nat) (st : Lz) (hi : i < data.size)
    (h : Inv data i st) : Inv data (i + 1) (lzStep data st i) := by
  obtain ⟨head, prev, tokens, skip⟩ := st
  obtain ⟨hsize, hexp, hvalid⟩ := h
  dsimp only at hsize hexp hvalid
  have hfold : tokens.toList.foldl expandToken .empty = expand tokens := by
    rw [expand, Array.foldl_toList]
  unfold lzStep
  dsimp only
  generalize hfound : (if i + 2 < data.size ∧ skip = 0 then
      findMatch data prev i (min 258 (data.size - i)) maxChain head[hash3 data i]! 0 0
      else (0, 0)) = found
  have good : Good data i (min 258 (data.size - i)) found := by
    have zero : Good data i (min 258 (data.size - i)) (0, 0) :=
      ⟨Nat.zero_le _, fun h => absurd rfl h, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
    subst hfound
    split
    · exact findMatch_spec _ _ _ _ _ _ _ _ zero
    · exact zero
  split
  · -- 直前の一致の途中
    rename_i hskip
    have e : i + 1 + (skip - 1) = i + skip := by omega
    exact ⟨by dsimp only; omega, by dsimp only; rw [e]; exact hexp, hvalid⟩
  · rename_i hskip
    have h0 : skip = 0 := by omega
    subst h0
    rw [Nat.add_zero] at hexp
    split
    · -- 一致
      rename_i hlen
      obtain ⟨hmax, hback, hrep⟩ := good
      have hb := hback (by omega)
      have e : i + 1 + (found.1 - 1) = i + found.1 := by omega
      refine ⟨by dsimp only; omega, ?_, ?_⟩
      rotate_left
      · dsimp only
        rw [Array.toList_push]
        refine valid_snoc _ _ _ hvalid ?_
        have hsz : (data.extract 0 i).size = i := by simp [ByteArray.size_extract]; omega
        rw [hfold, hexp, TokenOk, ite_eq_right (by dsimp only; omega)]
        exact ⟨by dsimp only; omega, by dsimp only; omega, hb.2.2, by rw [hsz]; exact hb.2.1⟩
      dsimp only
      rw [e, expand, Array.foldl_push, ← expand, hexp, expandToken, ite_eq_right (by dsimp only; omega)]
      exact copyBack_spec data found.2 found.1 i hb.1 hb.2.1 (by omega) hrep
    · -- リテラル
      refine ⟨by dsimp only; omega, ?_, ?_⟩
      rotate_left
      · dsimp only
        rw [Array.toList_push]
        refine valid_snoc _ _ _ hvalid ?_
        rw [TokenOk, ite_eq_left rfl]
        exact data[i]!.toNat_lt
      dsimp only
      rw [Nat.add_zero, expand, Array.foldl_push, ← expand, hexp, expandToken, ite_eq_left rfl]
      have : data[i]!.toNat.toUInt8 = data[i]! := by simp
      rw [this]
      exact push_extract data i hi

theorem tokenize_inv (data : ByteArray) :
    Inv data data.size ((List.range data.size).foldl (lzStep data) lzInit) := by
  have inv : ∀ n, n ≤ data.size → Inv data n ((List.range n).foldl (lzStep data) lzInit) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨Nat.zero_le _, ?_, trivial⟩
      show ByteArray.empty = data.extract 0 0
      simp
    | succ n ih =>
      intro hn
      rw [List.range_succ, List.foldl_append]
      exact lzStep_inv data n _ (by omega) (ih (by omega))
  exact inv data.size (Nat.le_refl _)

/-- `tokenize` の結果を展開すると、元のデータに戻る -/
theorem expand_tokenize (data : ByteArray) : expand (tokenize data) = data := by
  obtain ⟨h1, h2, _⟩ := tokenize_inv data
  have h0 : ((List.range data.size).foldl (lzStep data) lzInit).skip = 0 := by omega
  rw [tokenize, h2, h0]
  simp

theorem valid_tokenize (data : ByteArray) : Valid .empty (tokenize data).toList :=
  (tokenize_inv data).2.2

/-! ## 固定ハフマンでの全体の往復 -/

theorem reads_pure {α} (a : α) : Reads (pure a : M α) [] a := by
  intro s ext h
  exact ⟨rfl, by simpa using h⟩

theorem reads_bind {α β} {m : M α} {f : α → M β} {l l' : List Bool} {a : α} {b : β}
    (h1 : Reads m l a) (h2 : Reads (f a) l' b) : Reads (m >>= f) (l ++ l') b := by
  intro s ext h
  rw [List.append_assoc] at h
  obtain ⟨e1, r1⟩ := h1 s _ h
  obtain ⟨e2, r2⟩ := h2 _ ext r1
  have hp : s.pos + l.length + l'.length = s.pos + (l ++ l').length := by
    rw [List.length_append, Nat.add_assoc]
  rw [hp] at e2 r2
  refine ⟨?_, r2⟩
  simp only [bind, StateT.bind, Except.bind, e1, e2]

theorem reads_bits (v n : Nat) (hv : v < 2 ^ n) : Reads (bits n) (natBits v n) v := by
  intro s ext h
  have := bits_spec n v s ext h
  rw [Nat.mod_eq_of_lt hv] at this
  simpa using this

theorem reads_bit_one : Reads bit (natBits 1 1) 1 := by
  intro s ext h
  have e : natBits 1 1 = [true] := by decide
  rw [e] at h ⊢
  exact bit_spec h

/-! ### 表の有限チェック -/

theorem canonical_lit_lt :
    ∀ s ∈ List.range 288, (canonical fixedLitLengths)[s]! < 2 ^ fixedLitLengths[s]!
      ∧ 0 < fixedLitLengths[s]! := by native_decide

theorem canonical_dist_lt :
    ∀ d ∈ List.range 30, (canonical fixedDistLengths)[d]! < 2 ^ fixedDistLengths[d]! := by
  native_decide

theorem lenCode_ok : ∀ len ∈ List.range' 3 256,
    codeFor lenBase len < 29 ∧ lenBase[codeFor lenBase len]! ≤ len ∧
    len - lenBase[codeFor lenBase len]! < 2 ^ lenExtra[codeFor lenBase len]! := by native_decide

theorem distCode_ok : ∀ back ∈ List.range' 1 32768,
    codeFor distBase back < 30 ∧ distBase[codeFor distBase back]! ≤ back ∧
    back - distBase[codeFor distBase back]! < 2 ^ distExtra[codeFor distBase back]! := by
  native_decide

/-! ### 書き出されるビット列 -/

/-- トークン 1 つぶんのビット列 -/
def tokenBits (t : Token) : List Bool :=
  if t.back = 0 then codeword fixedLitLengths t.len
  else
    codeword fixedLitLengths (257 + codeFor lenBase t.len)
      ++ natBits (t.len - lenBase[codeFor lenBase t.len]!) lenExtra[codeFor lenBase t.len]!
      ++ codeword fixedDistLengths (codeFor distBase t.back)
      ++ natBits (t.back - distBase[codeFor distBase t.back]!) distExtra[codeFor distBase t.back]!

theorem put_lit (w : Writer) (hw : w.Ok) (s : Nat) (hs : s < 288) :
    let w' := w.put (canonical fixedLitLengths)[s]! fixedLitLengths[s]!
    w'.toBits = w.toBits ++ codeword fixedLitLengths s ∧ w'.Ok ∧ w'.n < 8 := by
  obtain ⟨h1, h2, h3⟩ := put_spec w _ _ hw (canonical_lit_lt s (List.mem_range.mpr hs)).1
  exact ⟨h1, h2, by omega⟩

theorem writeToken_spec (w : Writer) (hw : w.Ok) (out : ByteArray) (t : Token)
    (ht : TokenOk out t) :
    let w' := writeToken (canonical fixedLitLengths) fixedLitLengths
      (canonical fixedDistLengths) fixedDistLengths w t
    w'.toBits = w.toBits ++ tokenBits t ∧ w'.Ok ∧ w'.n < 8 := by
  unfold writeToken tokenBits
  unfold TokenOk at ht
  by_cases h0 : t.back = 0
  · rw [ite_eq_left h0] at ht
    simp only [ite_eq_left h0]
    exact put_lit w hw t.len (by omega)
  · rw [ite_eq_right h0] at ht
    simp only [ite_eq_right h0]
    obtain ⟨l1, l2, l3⟩ := lenCode_ok t.len (by rw [List.mem_range'_1]; omega)
    obtain ⟨d1, d2, d3⟩ := distCode_ok t.back (by rw [List.mem_range'_1]; omega)
    obtain ⟨a1, a2, _⟩ := put_lit w hw (257 + codeFor lenBase t.len) (by omega)
    obtain ⟨b1, b2, _⟩ := put_spec _ _ _ a2 l3
    obtain ⟨c1, c2, _⟩ := put_spec _ _ _ b2 (canonical_dist_lt _ (List.mem_range.mpr d1))
    obtain ⟨e1, e2, e3⟩ := put_spec _ _ _ c2 d3
    refine ⟨?_, e2, by omega⟩
    rw [e1, c1, b1, a1]
    simp only [codeword, List.append_assoc]

theorem writeTokens_spec (ts : List Token) (w : Writer) (out : ByteArray) (hw : w.Ok)
    (hn : w.n < 8) (hv : Valid out ts) :
    let w' := ts.foldl (writeToken (canonical fixedLitLengths) fixedLitLengths
      (canonical fixedDistLengths) fixedDistLengths) w
    w'.toBits = w.toBits ++ ts.flatMap tokenBits ∧ w'.Ok ∧ w'.n < 8 := by
  induction ts generalizing w out with
  | nil => simp [hw, hn]
  | cons t ts ih =>
    obtain ⟨h1, h2, h3⟩ := writeToken_spec w hw out t hv.1
    obtain ⟨i1, i2, i3⟩ := ih _ _ h2 h3 hv.2
    refine ⟨?_, i2, i3⟩
    rw [List.foldl_cons, i1, h1, List.flatMap_cons, List.append_assoc]

theorem align_bits (w : Writer) (hw : w.Ok) (hn : w.n < 8) :
    ∃ pad, pad < 8 ∧ dataBits w.align.out = w.toBits ++ natBits 0 pad := by
  unfold Writer.align
  by_cases h : w.n = 0
  · exact ⟨0, by omega, by simp [h, Writer.toBits, dataBits, natBits]⟩
  · rw [ite_eq_right (by simpa using h)]
    obtain ⟨h1, _, h3⟩ := put_spec w 0 (8 - w.n) hw (Nat.two_pow_pos _)
    have h0 : (w.put 0 (8 - w.n)).n = 0 := by omega
    refine ⟨8 - w.n, by omega, ?_⟩
    rw [← h1]
    simp [Writer.toBits, dataBits, h0, natBits]

/-! ### 先頭の 2 バイトは書き換わらない -/

theorem drain_prefix (out : ByteArray) (acc n : Nat) :
    out.data.toList <+: (Writer.drain out acc n).out.data.toList := by
  induction out, acc, n using Writer.drain.induct with
  | case1 out acc n h8 ih =>
    rw [Writer.drain, ite_eq_left h8]
    exact List.IsPrefix.trans (by simp [ByteArray.push]) ih
  | case2 out acc n h8 =>
    rw [Writer.drain, ite_eq_right h8]
    exact List.prefix_rfl

theorem put_prefix (w : Writer) (v len : Nat) :
    w.out.data.toList <+: (w.put v len).out.data.toList := drain_prefix _ _ _

theorem writeToken_prefix (a b c d : Array Nat) (w : Writer) (t : Token) :
    w.out.data.toList <+: (writeToken a b c d w t).out.data.toList := by
  unfold writeToken
  split
  · exact put_prefix _ _ _
  · exact (put_prefix _ _ _).trans <| (put_prefix _ _ _).trans <|
      (put_prefix _ _ _).trans (put_prefix _ _ _)

theorem writeTokens_prefix (a b c d : Array Nat) (ts : List Token) (w : Writer) :
    w.out.data.toList <+: (ts.foldl (writeToken a b c d) w).out.data.toList := by
  induction ts generalizing w with
  | nil => exact List.prefix_rfl
  | cons t ts ih => exact (writeToken_prefix a b c d w t).trans (ih _)

theorem deflateFixed_prefix (w : Writer) (data : ByteArray) :
    w.out.data.toList <+: (deflateFixed w data).out.data.toList := by
  have align_prefix (w : Writer) : w.out.data.toList <+: w.align.out.data.toList := by
    unfold Writer.align
    split
    · exact List.prefix_rfl
    · exact put_prefix _ _ _
  unfold deflateFixed
  exact (put_prefix _ _ _).trans <| (put_prefix _ _ _).trans <|
    (writeTokens_prefix _ _ _ _ _ _).trans <| (put_prefix _ _ _).trans (align_prefix _)

/-- 固定ハフマンのブロック全体のビット列 -/
def blockBits (data : ByteArray) : List Bool :=
  natBits 1 1 ++ natBits 1 2 ++
    ((tokenize data).toList.flatMap tokenBits ++ codeword fixedLitLengths 256)

theorem deflateFixed_bits (w : Writer) (data : ByteArray) (hw : w.Ok) :
    ∃ pad, pad < 8 ∧
      dataBits (deflateFixed w data).out = w.toBits ++ blockBits data ++ natBits 0 pad := by
  obtain ⟨a1, a2, _⟩ := put_spec w 1 1 hw (by decide)
  obtain ⟨b1, b2, b3⟩ := put_spec _ 1 2 a2 (by decide)
  obtain ⟨c1, c2, c3⟩ := writeTokens_spec _ _ _ b2 (by omega) (valid_tokenize data)
  obtain ⟨d1, d2, d3⟩ := put_lit _ c2 256 (by decide)
  obtain ⟨pad, hp, e⟩ := align_bits _ d2 d3
  refine ⟨pad, hp, ?_⟩
  unfold deflateFixed
  dsimp only
  rw [e, d1, c1, b1, a1]
  simp only [blockBits, List.append_assoc]

/-! ### 展開側 -/

theorem copyBack_size (out : ByteArray) (back len : Nat) :
    (copyBack out back len).size = out.size + len := by
  induction len generalizing out with
  | zero => rfl
  | succ len ih => rw [copyBack, ih, ByteArray.size_push]; omega

theorem expandToken_size_le (out : ByteArray) (t : Token) :
    out.size ≤ (expandToken out t).size := by
  unfold expandToken
  split
  · rw [ByteArray.size_push]; omega
  · rw [copyBack_size]; omega

theorem foldl_size_le (ts : List Token) (out : ByteArray) :
    out.size ≤ (ts.foldl expandToken out).size := by
  induction ts generalizing out with
  | nil => exact Nat.le_refl _
  | cons t ts ih => exact Nat.le_trans (expandToken_size_le out t) (ih _)

theorem codes_end (limit fuel : Nat) (out : ByteArray) :
    Reads (inflateCodes (Huff.build fixedLitLengths) (Huff.build fixedDistLengths) limit
      (fuel + 1) out) (codeword fixedLitLengths 256) out := by
  rw [← List.append_nil (codeword _ _), inflateCodes]
  refine reads_bind (decode_fixedLit 256 (by decide)) ?_
  rw [ite_eq_right (by decide), ite_eq_left rfl]
  exact reads_pure _

theorem codes_step (limit fuel : Nat) (out result : ByteArray) (t : Token) (rest : List Bool)
    (ht : TokenOk out t) (hlim : (expandToken out t).size ≤ limit)
    (h : Reads (inflateCodes (Huff.build fixedLitLengths) (Huff.build fixedDistLengths) limit
      fuel (expandToken out t)) rest result) :
    Reads (inflateCodes (Huff.build fixedLitLengths) (Huff.build fixedDistLengths) limit
      (fuel + 1) out) (tokenBits t ++ rest) result := by
  unfold TokenOk at ht
  unfold expandToken at h hlim
  unfold tokenBits
  rw [inflateCodes]
  by_cases h0 : t.back = 0
  · rw [ite_eq_left h0] at ht h hlim
    rw [ite_eq_left h0]
    rw [ByteArray.size_push] at hlim
    refine reads_bind (decode_fixedLit t.len (by omega)) ?_
    rw [ite_eq_left ht, ite_eq_right (by omega)]
    exact h
  · rw [ite_eq_right h0] at ht h hlim
    rw [ite_eq_right h0]
    rw [copyBack_size] at hlim
    obtain ⟨l1, l2, l3⟩ := lenCode_ok t.len (by rw [List.mem_range'_1]; omega)
    obtain ⟨d1, d2, d3⟩ := distCode_ok t.back (by rw [List.mem_range'_1]; omega)
    have hl : lenBase.size = 29 := rfl
    have hd : distBase.size = 30 := rfl
    simp only [List.append_assoc]
    refine reads_bind (decode_fixedLit (257 + codeFor lenBase t.len) (by omega)) ?_
    have e : 257 + codeFor lenBase t.len - 257 = codeFor lenBase t.len := by omega
    rw [ite_eq_right (by omega), ite_eq_right (by omega), e, ite_eq_right (by omega)]
    refine reads_bind (reads_bits _ _ l3) ?_
    refine reads_bind (decode_fixedDist _ d1) ?_
    rw [ite_eq_right (by omega)]
    refine reads_bind (reads_bits _ _ d3) ?_
    have el : lenBase[codeFor lenBase t.len]! + (t.len - lenBase[codeFor lenBase t.len]!)
        = t.len := by omega
    have ed : distBase[codeFor distBase t.back]! + (t.back - distBase[codeFor distBase t.back]!)
        = t.back := by omega
    rw [el, ed, ite_eq_right (by omega), ite_eq_right (by omega)]
    exact h

theorem codes_spec (limit : Nat) (ts : List Token) (out : ByteArray) (fuel : Nat)
    (hv : Valid out ts) (hf : ts.length < fuel)
    (hlim : (ts.foldl expandToken out).size ≤ limit) :
    Reads (inflateCodes (Huff.build fixedLitLengths) (Huff.build fixedDistLengths) limit fuel out)
      (ts.flatMap tokenBits ++ codeword fixedLitLengths 256) (ts.foldl expandToken out) := by
  induction ts generalizing out fuel with
  | nil =>
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    simp only [List.flatMap_nil, List.nil_append, List.foldl_nil]
    exact codes_end limit f out
  | cons t ts ih =>
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    rw [List.flatMap_cons, List.append_assoc]
    refine codes_step limit f out _ t _ hv.1 (Nat.le_trans (foldl_size_le ts _) hlim) ?_
    exact ih _ f hv.2 (by simp at hf; omega) hlim

theorem blocks_spec (data : ByteArray) (limit codeFuel fuel : Nat) (hl : data.size ≤ limit)
    (hf : (tokenize data).toList.length < codeFuel) :
    Reads (inflateBlocks limit codeFuel (fuel + 1) .empty) (blockBits data) data := by
  have hfold : (tokenize data).toList.foldl expandToken .empty = data := by
    rw [Array.foldl_toList]; exact expand_tokenize data
  have hc := codes_spec limit _ .empty codeFuel (valid_tokenize data) hf (by rw [hfold]; exact hl)
  rw [hfold] at hc
  rw [blockBits, List.append_assoc, inflateBlocks]
  refine reads_bind reads_bit_one (reads_bind (reads_bits 1 2 (by decide)) ?_)
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl, pure_bind,
    ← List.append_nil (_ ++ codeword fixedLitLengths 256)]
  refine reads_bind hc ?_
  dsimp only
  rw [ite_eq_left rfl]
  exact reads_pure _

/-! ### zlib の枠 -/

theorem length_byteBits (l : List UInt8) : (byteBits l).length = 8 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have e : byteBits (b :: l) = natBits b.toNat 8 ++ byteBits l := by simp [byteBits]
    rw [e, List.length_append, length_natBits, ih, List.length_cons]
    omega

theorem length_tokenBits_pos (out : ByteArray) (t : Token) (ht : TokenOk out t) :
    1 ≤ (tokenBits t).length := by
  unfold TokenOk at ht
  unfold tokenBits
  by_cases h0 : t.back = 0
  · rw [ite_eq_left h0] at ht ⊢
    have := (canonical_lit_lt t.len (List.mem_range.mpr (by omega))).2
    simp only [codeword, length_natBits]
    omega
  · rw [ite_eq_right h0] at ht ⊢
    obtain ⟨l1, _, _⟩ := lenCode_ok t.len (by rw [List.mem_range'_1]; omega)
    have := (canonical_lit_lt (257 + codeFor lenBase t.len) (List.mem_range.mpr (by omega))).2
    simp only [codeword, List.length_append, length_natBits]
    omega

theorem length_le_bits (ts : List Token) (out : ByteArray) (hv : Valid out ts) :
    ts.length ≤ (ts.flatMap tokenBits).length := by
  induction ts generalizing out with
  | nil => simp
  | cons t ts ih =>
    have := length_tokenBits_pos out t hv.1
    have := ih _ hv.2
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    omega

theorem split_be32 (x : Nat) (h : x < 2 ^ 32) :
    (x >>> 24 % 256) <<< 24 ||| (x >>> 16 % 256) <<< 16 ||| (x >>> 8 % 256) <<< 8 ||| x % 256
      = x := by
  have e : (256 : Nat) = 2 ^ 8 := rfl
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [e, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight]
  by_cases h32 : i < 32
  · have : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ 24 ≤ i := by omega
    rcases this with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h1
    · have a : ¬ 24 ≤ i := by omega
      have b : ¬ 16 ≤ i := by omega
      have c : ¬ 8 ≤ i := by omega
      simp [a, b, c, h1]
    · have a : ¬ 24 ≤ i := by omega
      have b : ¬ 16 ≤ i := by omega
      have c : ¬ i < 8 := by omega
      have d : i - 8 < 8 := by omega
      have f : 8 + (i - 8) = i := by omega
      simp [a, b, c, h1, d, f]
    · have a : ¬ 24 ≤ i := by omega
      have c : ¬ i < 8 := by omega
      have c' : ¬ i - 8 < 8 := by omega
      have d : i - 16 < 8 := by omega
      have f : 16 + (i - 16) = i := by omega
      simp [a, c, c', h1, d, f]
    · have c : ¬ i < 8 := by omega
      have c' : ¬ i - 8 < 8 := by omega
      have c'' : ¬ i - 16 < 8 := by omega
      have d : i - 24 < 8 := by omega
      have f : 24 + (i - 24) = i := by omega
      simp [c, c', c'', h1, d, f]
  · have hx : x.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) (by omega)))
    have a : ¬ i - 24 < 8 := by omega
    have b : ¬ i - 16 < 8 := by omega
    have c : ¬ i - 8 < 8 := by omega
    have d : ¬ i < 8 := by omega
    simp [a, b, c, d, hx]

theorem be32_pushBe32 (b : ByteArray) (v : UInt32) : be32 (pushBe32 b v) b.size = v.toNat := by
  have get (k : Nat) (x : UInt8)
      (h : (pushBe32 b v).data[b.size + k]? = some x) : (pushBe32 b v)[b.size + k]! = x := by
    obtain ⟨hlt, hx⟩ := Array.getElem?_eq_some_iff.mp h
    rw [getElem!_pos (pushBe32 b v) (b.size + k) hlt]
    exact hx
  have hs : b.data.size = b.size := rfl
  have hd : (pushBe32 b v).data = b.data ++
      #[(v >>> 24).toUInt8, (v >>> 16).toUInt8, (v >>> 8).toUInt8, v.toUInt8] := by
    apply Array.ext'
    simp [pushBe32, ByteArray.data_push]
  have tail (k : Nat) : (pushBe32 b v).data[b.size + k]? =
      #[(v >>> 24).toUInt8, (v >>> 16).toUInt8, (v >>> 8).toUInt8, v.toUInt8][k]? := by
    rw [hd, Array.getElem?_append_right (by omega), hs, Nat.add_sub_cancel_left]
  have h0 := get 0 (v >>> 24).toUInt8 (tail 0)
  have h1 := get 1 (v >>> 16).toUInt8 (tail 1)
  have h2 := get 2 (v >>> 8).toUInt8 (tail 2)
  have h3 := get 3 v.toUInt8 (tail 3)
  rw [Nat.add_zero] at h0
  unfold be32
  rw [h0, h1, h2, h3]
  simpa [UInt32.toNat_shiftRight] using split_be32 v.toNat v.toNat_lt

/-- 固定ハフマンで圧縮したものを展開すると、元のデータに戻る -/
theorem decompress_compressFixed (data : ByteArray) (limit : Nat) (hl : data.size ≤ limit) :
    decompress (compressFixed data) limit = .ok data := by
  let w0 : Writer := { out := ByteArray.empty.push 0x78 |>.push 0x9c }
  let w := deflateFixed w0 data
  let z := pushBe32 w.out (adler32 data)
  have hz : compressFixed data = z := rfl
  have hw0 : w0.Ok := Nat.two_pow_pos 0
  have hbits0 : w0.toBits = byteBits [0x78, 0x9c] := by rfl
  obtain ⟨pad, hpad, hbits⟩ := deflateFixed_bits w0 data hw0
  have hbits' : dataBits w.out = byteBits [0x78, 0x9c] ++ blockBits data ++ natBits 0 pad := by
    rw [← hbits0]; exact hbits
  -- 先頭の 2 バイトと長さ
  obtain ⟨tail, htail⟩ := deflateFixed_prefix w0 data
  have hbytes : z.data.toList = (0x78 : UInt8) :: (0x9c : UInt8) :: (tail ++
      [(adler32 data >>> 24).toUInt8, (adler32 data >>> 16).toUInt8,
       (adler32 data >>> 8).toUInt8, (adler32 data).toUInt8]) := by
    have : w.out.data.toList = (0x78 : UInt8) :: (0x9c : UInt8) :: tail := by
      rw [show w = deflateFixed w0 data from rfl, ← htail]
      rfl
    simp [z, pushBe32, ByteArray.push, this]
  have hsize : z.size = w.out.size + 4 := by
    simp [z, pushBe32, ByteArray.size_push]
  have hlen : 8 * w.out.size = 16 + (blockBits data).length + pad := by
    have := congrArg List.length hbits'
    rw [dataBits, length_byteBits] at this
    simp only [List.length_append, length_byteBits, length_natBits, List.length_cons,
      List.length_nil, Array.length_toList] at this
    exact this
  have hblock : 3 ≤ (blockBits data).length := by
    simp only [blockBits, List.length_append, length_natBits]; omega
  have h0 : z[0]! = 0x78 := by
    have hlt : 0 < z.size := by omega
    rw [getElem!_pos z 0 hlt]
    show z.data[0]'hlt = 0x78
    rw [← Array.getElem_toList]
    simp [hbytes]
  have h1 : z[1]! = 0x9c := by
    have hlt : 1 < z.size := by omega
    rw [getElem!_pos z 1 hlt]
    show z.data[1]'hlt = 0x9c
    rw [← Array.getElem_toList]
    simp [hbytes]
  -- 展開
  let fuel := z.size * 8 + 1
  have hfuel : (tokenize data).toList.length < fuel := by
    have := length_le_bits _ _ (valid_tokenize data)
    have : ((tokenize data).toList.flatMap tokenBits).length ≤ (blockBits data).length := by
      simp only [blockBits, List.length_append]; omega
    omega
  have hat : At { data := z, pos := 16 } (blockBits data ++ (natBits 0 pad ++
      byteBits [(adler32 data >>> 24).toUInt8, (adler32 data >>> 16).toUInt8,
       (adler32 data >>> 8).toUInt8, (adler32 data).toUInt8])) := by
    have : dataBits z = dataBits w.out ++
        byteBits [(adler32 data >>> 24).toUInt8, (adler32 data >>> 16).toUInt8,
          (adler32 data >>> 8).toUInt8, (adler32 data).toUInt8] := by
      simp [dataBits, z, pushBe32, ByteArray.push, byteBits_append, byteBits]
    unfold At
    dsimp only
    rw [this, hbits']
    simp only [List.append_assoc]
    rw [List.drop_left' (by rw [length_byteBits]; rfl)]
    exact List.prefix_rfl
  have hrun : inflate limit { data := z, pos := 16 }
      = .ok (data, { data := z, pos := 16 + (blockBits data).length }) := by
    have := (blocks_spec data limit fuel (z.size * 8) hl hfuel _ _ hat).1
    exact this
  have htailpos : (16 + (blockBits data).length + 7) / 8 = w.out.size := by omega
  have hadler : be32 z w.out.size = (adler32 data).toNat := be32_pushBe32 _ _
  rw [hz]
  unfold decompress
  rw [ite_eq_right (by omega), h0, h1]
  simp only [StateT.run, bind, Except.bind, pure, Except.pure]
  rw [ite_eq_right (by decide), hrun]
  dsimp only
  rw [htailpos, ite_eq_right (by omega), ite_eq_right (by simp [hadler])]

end Hlang.Zlib
