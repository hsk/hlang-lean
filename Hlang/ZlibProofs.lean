import Hlang.Zlib

/-!
`Hlang.Zlib` の性質の証明。

1. ビット列: 書いた値は、同じ幅で読むと戻る（`readAll_writeAll`）
2. ハフマン符号: 検査 `codeOk` を通った表では、符号語の後ろに何が続いても元の記号が復号される。
   固定ハフマンの表は検査を通る。プレフィックス性もそこから従う
3. LZ77: `tokenize` の結果を展開すると元のデータに戻る（`expand_tokenize`）
4. 全体の往復: `decompress_compress` と `decompress_compressFixed`

`compress` は、動的ハフマンの表を実行時に `planOk` で検査し、不合格なら固定ハフマンを使う。
そのため、符号長を作る処理（`codeLengths`）の正しさは、ここでは示していない。
-/

namespace Hlang.Zlib

/-! ## ビット列 -/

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

/-! ## ハフマン符号 -/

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

/-- 記号 `s` の符号語。送る順に並べる -/
def codeword (lengths : Array Nat) (s : Nat) : List Bool :=
  natBits (canonical lengths)[s]! lengths[s]!

theorem symOk_spec {lengths : Array Nat} {s : Nat} (h : symOk lengths s = true) :
    s < lengths.size ∧ 0 < lengths[s]! := by
  simpa [symOk] using h

theorem codeOk_spec {lengths : Array Nat} (hc : codeOk lengths = true) {s : Nat}
    (hs : symOk lengths s = true) :
    (canonical lengths)[s]! < 2 ^ lengths[s]! ∧
    pureWalk (Huff.build lengths) 15 1 0 0 0 (codeword lengths s) = some (s, []) := by
  obtain ⟨h1, h2⟩ := symOk_spec hs
  have := List.all_eq_true.mp hc s (List.mem_range.mpr h1)
  rw [Bool.or_eq_true] at this
  rcases this with h | h
  · have : lengths[s]! = 0 := by simpa using h
    omega
  · rw [Bool.and_eq_true] at h
    exact ⟨of_decide_eq_true h.1, by simpa [codeword] using h.2⟩

/-- 検査を通った表では、後ろに何が続いても元の記号に復号される -/
theorem decode_of_ok {lengths : Array Nat} (hc : codeOk lengths = true) {sym : Nat}
    (hs : symOk lengths sym = true) :
    Reads (Huff.build lengths).decode (codeword lengths sym) sym := by
  intro st ext ha
  obtain ⟨h1, _, h3⟩ := walk_spec _ _ _ _ _ _ (codeword lengths sym) [] ext sym st
    (codeOk_spec hc hs).2 ha
  exact ⟨by simpa [Huff.decode] using h1, by simpa using h3⟩

theorem check_fixedLit : codeOk fixedLitLengths = true := by native_decide
theorem check_fixedDist : codeOk fixedDistLengths = true := by native_decide

theorem symOk_fixedLit : ∀ s ∈ List.range 288, symOk fixedLitLengths s = true := by native_decide
theorem symOk_fixedDist : ∀ s ∈ List.range 30, symOk fixedDistLengths s = true := by native_decide

theorem decode_fixedLit (sym : Nat) (hs : sym < 288) :
    Reads (Huff.build fixedLitLengths).decode (codeword fixedLitLengths sym) sym :=
  decode_of_ok check_fixedLit (symOk_fixedLit sym (List.mem_range.mpr hs))

theorem decode_fixedDist (sym : Nat) (hs : sym < 30) :
    Reads (Huff.build fixedDistLengths).decode (codeword fixedDistLengths sym) sym :=
  decode_of_ok check_fixedDist (symOk_fixedDist sym (List.mem_range.mpr hs))

theorem prefix_free_of_ok {lengths : Array Nat} (hc : codeOk lengths = true) (s t : Nat)
    (hs : symOk lengths s = true) (ht : symOk lengths t = true)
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
  have d1 := (decode_of_ok hc ht st [] (by simpa using hat)).1
  have d2 := (decode_of_ok hc hs st u (by rwa [hu])).1
  rw [d1] at d2
  injection d2 with d2
  injection d2 with d2 _
  exact d2.symm

theorem fixedLit_prefix_free (s t : Nat) (hs : s < 288) (ht : t < 288)
    (hp : codeword fixedLitLengths s <+: codeword fixedLitLengths t) : s = t :=
  prefix_free_of_ok check_fixedLit s t (symOk_fixedLit s (List.mem_range.mpr hs))
    (symOk_fixedLit t (List.mem_range.mpr ht)) hp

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

/-! ## 読み書きの組み立て -/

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

theorem reads_bit (v : Nat) (hv : v < 2) : Reads bit (natBits v 1) v := by
  intro s ext h
  have e : natBits v 1 = [v.testBit 0] := by simp [natBits]
  have ev : (v.testBit 0).toNat = v := by rw [Nat.toNat_testBit]; omega
  rw [e] at h ⊢
  have := bit_spec h
  rw [ev] at this
  exact this

/-- 読み出し位置が `p` のときの `Reads`。バイト境界まで飛ばす処理は位置による -/
def ReadsAt {α} (p : Nat) (m : M α) (l : List Bool) (a : α) : Prop :=
  ∀ (s : Bits) (ext : List Bool), s.pos = p → At s (l ++ ext) →
    m s = .ok (a, { s with pos := p + l.length }) ∧ At { s with pos := p + l.length } ext

theorem Reads.readsAt {α} {m : M α} {l : List Bool} {a : α} (h : Reads m l a) (p : Nat) :
    ReadsAt p m l a := by
  intro s ext hp ha
  subst hp
  exact h s ext ha

theorem readsAt_bind {α β} {m : M α} {f : α → M β} {p : Nat} {l l' : List Bool} {a : α} {b : β}
    (h1 : ReadsAt p m l a) (h2 : ReadsAt (p + l.length) (f a) l' b) :
    ReadsAt p (m >>= f) (l ++ l') b := by
  intro s ext hp h
  rw [List.append_assoc] at h
  obtain ⟨e1, r1⟩ := h1 s _ hp h
  obtain ⟨e2, r2⟩ := h2 _ ext rfl r1
  have hl : p + l.length + l'.length = p + (l ++ l').length := by
    rw [List.length_append, Nat.add_assoc]
  rw [hl] at e2 r2
  refine ⟨?_, r2⟩
  simp only [bind, StateT.bind, Except.bind, e1, e2]

/-! ## 書き込みの組み立て -/

/-- `w` から `w'` までに、ビット列 `l` を書いた -/
def Writes (w w' : Writer) (l : List Bool) : Prop :=
  w'.toBits = w.toBits ++ l ∧ w'.Ok ∧ w'.n < 8 ∧ w.out.data.toList <+: w'.out.data.toList

theorem Writes.refl {w : Writer} (hw : w.Ok) (hn : w.n < 8) : Writes w w [] :=
  ⟨by simp, hw, hn, List.prefix_rfl⟩

theorem Writes.trans {a b c : Writer} {l l' : List Bool} (h : Writes a b l) (h' : Writes b c l') :
    Writes a c (l ++ l') :=
  ⟨by rw [h'.1, h.1, List.append_assoc], h'.2.1, h'.2.2.1, h.2.2.2.trans h'.2.2.2⟩

theorem drain_prefix (out : ByteArray) (acc n : Nat) :
    out.data.toList <+: (Writer.drain out acc n).out.data.toList := by
  induction out, acc, n using Writer.drain.induct with
  | case1 out acc n h8 ih =>
    rw [Writer.drain, ite_eq_left h8]
    exact List.IsPrefix.trans (by simp [ByteArray.push]) ih
  | case2 out acc n h8 =>
    rw [Writer.drain, ite_eq_right h8]
    exact List.prefix_rfl

theorem put_writes {w : Writer} (hw : w.Ok) (v len : Nat) (hv : v < 2 ^ len) :
    Writes w (w.put v len) (natBits v len) := by
  obtain ⟨h1, h2, h3⟩ := put_spec w v len hw hv
  exact ⟨h1, h2, by omega, drain_prefix _ _ _⟩

theorem foldl_writes {α} (f : Writer → α → Writer) (g : α → List Bool) (xs : List α)
    (h : ∀ x ∈ xs, ∀ w : Writer, w.Ok → w.n < 8 → Writes w (f w x) (g x))
    (w : Writer) (hw : w.Ok) (hn : w.n < 8) : Writes w (xs.foldl f w) (xs.flatMap g) := by
  induction xs generalizing w with
  | nil => exact Writes.refl hw hn
  | cons x xs ih =>
    have h1 := h x (by simp) w hw hn
    exact h1.trans (ih (fun y hy => h y (by simp [hy])) _ h1.2.1 h1.2.2.1)

theorem align_writes {w : Writer} (hw : w.Ok) (hn : w.n < 8) :
    Writes w w.align (natBits 0 ((8 - w.n) % 8)) ∧ w.align.n = 0 := by
  unfold Writer.align
  by_cases h : w.n = 0
  · have e : (8 - w.n) % 8 = 0 := by omega
    rw [ite_eq_left (by simpa using h), e]
    exact ⟨Writes.refl hw hn, h⟩
  · have e : (8 - w.n) % 8 = 8 - w.n := by omega
    rw [ite_eq_right (by simpa using h), e]
    have h3 := (put_spec w 0 (8 - w.n) hw (Nat.two_pow_pos _)).2.2
    exact ⟨put_writes hw 0 _ (Nat.two_pow_pos _), by omega⟩

theorem length_byteBits (l : List UInt8) : (byteBits l).length = 8 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have e : byteBits (b :: l) = natBits b.toNat 8 ++ byteBits l := by simp [byteBits]
    rw [e, List.length_append, length_natBits, ih, List.length_cons]
    omega

theorem toBits_mod {w : Writer} (hn : w.n < 8) : w.toBits.length % 8 = w.n := by
  rw [Writer.toBits, List.length_append, length_byteBits, length_natBits]
  omega

/-! ## ハフマン符号のブロック -/

theorem lenCode_ok : ∀ len ∈ List.range' 3 256,
    codeFor lenBase len < 29 ∧ lenBase[codeFor lenBase len]! ≤ len ∧
    len - lenBase[codeFor lenBase len]! < 2 ^ lenExtra[codeFor lenBase len]! := by native_decide

theorem distCode_ok : ∀ back ∈ List.range' 1 32768,
    codeFor distBase back < 30 ∧ distBase[codeFor distBase back]! ≤ back ∧
    back - distBase[codeFor distBase back]! < 2 ^ distExtra[codeFor distBase back]! := by
  native_decide

/-- トークン 1 つぶんのビット列 -/
def tokenBits (litLen distLen : Array Nat) (t : Token) : List Bool :=
  if t.back = 0 then codeword litLen t.len
  else
    codeword litLen (257 + codeFor lenBase t.len)
      ++ natBits (t.len - lenBase[codeFor lenBase t.len]!) lenExtra[codeFor lenBase t.len]!
      ++ codeword distLen (codeFor distBase t.back)
      ++ natBits (t.back - distBase[codeFor distBase t.back]!) distExtra[codeFor distBase t.back]!

theorem put_code {lengths : Array Nat} (hc : codeOk lengths = true) {s : Nat}
    (hs : symOk lengths s = true) {w : Writer} (hw : w.Ok) :
    Writes w (w.put (canonical lengths)[s]! lengths[s]!) (codeword lengths s) :=
  put_writes hw _ _ (codeOk_spec hc hs).1

theorem writeToken_writes {litLen distLen : Array Nat} (hl : codeOk litLen = true)
    (hd : codeOk distLen = true) {out : ByteArray} {t : Token} (ht : TokenOk out t)
    (hc : tokenCoded litLen distLen t = true) {w : Writer} (hw : w.Ok) (hn : w.n < 8) :
    Writes w (writeToken (canonical litLen) litLen (canonical distLen) distLen w t)
      (tokenBits litLen distLen t) := by
  unfold writeToken tokenBits
  unfold tokenCoded at hc
  unfold TokenOk at ht
  by_cases h0 : t.back = 0
  · rw [ite_eq_left h0] at hc
    simp only [ite_eq_left h0]
    exact put_code hl hc hw
  · rw [ite_eq_right h0] at ht hc
    rw [Bool.and_eq_true] at hc
    simp only [ite_eq_right h0]
    obtain ⟨_, _, l3⟩ := lenCode_ok t.len (by rw [List.mem_range'_1]; omega)
    obtain ⟨_, _, d3⟩ := distCode_ok t.back (by rw [List.mem_range'_1]; omega)
    have a := put_code hl hc.1 hw
    have b := a.trans (put_writes a.2.1 _ _ l3)
    have c := b.trans (put_code hd hc.2 b.2.1)
    exact c.trans (put_writes c.2.1 _ _ d3)

theorem writeTokens_writes {litLen distLen : Array Nat} (hl : codeOk litLen = true)
    (hd : codeOk distLen = true) (ts : List Token) (out : ByteArray) (hv : Valid out ts)
    (hc : ∀ t ∈ ts, tokenCoded litLen distLen t = true) (w : Writer) (hw : w.Ok) (hn : w.n < 8) :
    Writes w (ts.foldl (writeToken (canonical litLen) litLen (canonical distLen) distLen) w)
      (ts.flatMap (tokenBits litLen distLen)) := by
  induction ts generalizing w out with
  | nil => exact Writes.refl hw hn
  | cons t ts ih =>
    have h1 := writeToken_writes hl hd hv.1 (hc t (by simp)) hw hn
    exact h1.trans (ih _ hv.2 (fun x hx => hc x (by simp [hx])) _ h1.2.1 h1.2.2.1)

/-- ブロックの中身（トークンと終端記号）のビット列 -/
def bodyBits (litLen distLen : Array Nat) (ts : List Token) : List Bool :=
  ts.flatMap (tokenBits litLen distLen) ++ codeword litLen 256

theorem writeBody_writes {litLen distLen : Array Nat} (hl : codeOk litLen = true)
    (hd : codeOk distLen = true) (h256 : symOk litLen 256 = true) {out : ByteArray}
    {ts : Array Token} (hv : Valid out ts.toList)
    (hc : ∀ t ∈ ts.toList, tokenCoded litLen distLen t = true)
    {w : Writer} (hw : w.Ok) (hn : w.n < 8) :
    Writes w (writeBody w litLen distLen ts) (bodyBits litLen distLen ts.toList) := by
  have h1 := writeTokens_writes hl hd ts.toList out hv hc w hw hn
  unfold writeBody
  dsimp only
  rw [← Array.foldl_toList]
  exact h1.trans (put_code hl h256 h1.2.1)

theorem copyBack_size (out : ByteArray) (back len : Nat) :
    (copyBack out back len).size = out.size + len := by
  induction len generalizing out with
  | zero => rfl
  | succ len ih => rw [copyBack, ih, ByteArray.size_push]; omega

theorem expandToken_size (out : ByteArray) (t : Token) :
    (expandToken out t).size = out.size + tokenSize t := by
  unfold expandToken tokenSize
  split
  · rw [ByteArray.size_push]
  · rw [copyBack_size]

theorem foldl_size (ts : List Token) (out : ByteArray) :
    (ts.foldl expandToken out).size = out.size + (ts.map tokenSize).sum := by
  induction ts generalizing out with
  | nil => simp
  | cons t ts ih =>
    rw [List.foldl_cons, ih, expandToken_size, List.map_cons, List.sum_cons]
    omega

theorem codes_step {litLen distLen : Array Nat} (hl : codeOk litLen = true)
    (hd : codeOk distLen = true) (limit fuel : Nat) (out result : ByteArray) (t : Token)
    (rest : List Bool) (ht : TokenOk out t) (hc : tokenCoded litLen distLen t = true)
    (hlim : (expandToken out t).size ≤ limit)
    (h : Reads (inflateCodes (Huff.build litLen) (Huff.build distLen) limit fuel
      (expandToken out t)) rest result) :
    Reads (inflateCodes (Huff.build litLen) (Huff.build distLen) limit (fuel + 1) out)
      (tokenBits litLen distLen t ++ rest) result := by
  unfold TokenOk at ht
  unfold tokenCoded at hc
  unfold expandToken at h hlim
  unfold tokenBits
  rw [inflateCodes]
  by_cases h0 : t.back = 0
  · rw [ite_eq_left h0] at ht h hlim hc
    rw [ite_eq_left h0]
    rw [ByteArray.size_push] at hlim
    refine reads_bind (decode_of_ok hl hc) ?_
    rw [ite_eq_left ht, ite_eq_right (by omega)]
    exact h
  · rw [ite_eq_right h0] at ht h hlim hc
    rw [ite_eq_right h0]
    rw [Bool.and_eq_true] at hc
    rw [copyBack_size] at hlim
    obtain ⟨l1, l2, l3⟩ := lenCode_ok t.len (by rw [List.mem_range'_1]; omega)
    obtain ⟨d1, d2, d3⟩ := distCode_ok t.back (by rw [List.mem_range'_1]; omega)
    have hls : lenBase.size = 29 := rfl
    have hds : distBase.size = 30 := rfl
    simp only [List.append_assoc]
    refine reads_bind (decode_of_ok hl hc.1) ?_
    have e : 257 + codeFor lenBase t.len - 257 = codeFor lenBase t.len := by omega
    rw [ite_eq_right (by omega), ite_eq_right (by omega), e, ite_eq_right (by omega)]
    refine reads_bind (reads_bits _ _ l3) ?_
    refine reads_bind (decode_of_ok hd hc.2) ?_
    rw [ite_eq_right (by omega)]
    refine reads_bind (reads_bits _ _ d3) ?_
    have el : lenBase[codeFor lenBase t.len]! + (t.len - lenBase[codeFor lenBase t.len]!)
        = t.len := by omega
    have ed : distBase[codeFor distBase t.back]! + (t.back - distBase[codeFor distBase t.back]!)
        = t.back := by omega
    rw [el, ed, ite_eq_right (by omega), ite_eq_right (by omega)]
    exact h

theorem codes_spec {litLen distLen : Array Nat} (hl : codeOk litLen = true)
    (hd : codeOk distLen = true) (h256 : symOk litLen 256 = true) (limit : Nat) (ts : List Token)
    (out : ByteArray) (fuel : Nat) (hv : Valid out ts)
    (hc : ∀ t ∈ ts, tokenCoded litLen distLen t = true) (hf : ts.length < fuel)
    (hlim : (ts.foldl expandToken out).size ≤ limit) :
    Reads (inflateCodes (Huff.build litLen) (Huff.build distLen) limit fuel out)
      (bodyBits litLen distLen ts) (ts.foldl expandToken out) := by
  unfold bodyBits
  induction ts generalizing out fuel with
  | nil =>
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    simp only [List.flatMap_nil, List.nil_append, List.foldl_nil]
    rw [← List.append_nil (codeword _ _), inflateCodes]
    refine reads_bind (decode_of_ok hl h256) ?_
    rw [ite_eq_right (by decide), ite_eq_left rfl]
    exact reads_pure _
  | cons t ts ih =>
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    rw [List.flatMap_cons, List.append_assoc]
    have hsize : (expandToken out t).size ≤ limit := by
      rw [List.foldl_cons, foldl_size] at hlim; omega
    refine codes_step hl hd limit f out _ t _ hv.1 (hc t (by simp)) hsize ?_
    exact ih _ f hv.2 (fun x hx => hc x (by simp [hx])) (by simp at hf; omega) hlim

theorem length_le_body {litLen distLen : Array Nat} (ts : List Token)
    (hc : ∀ t ∈ ts, tokenCoded litLen distLen t = true) :
    ts.length ≤ (bodyBits litLen distLen ts).length := by
  have : ts.length ≤ (ts.flatMap (tokenBits litLen distLen)).length := by
    induction ts with
    | nil => simp
    | cons t ts ih =>
      have h1 : 1 ≤ (tokenBits litLen distLen t).length := by
        have h := hc t (by simp)
        unfold tokenCoded at h
        unfold tokenBits
        split at h <;> rename_i h0
        · rw [ite_eq_left h0]
          have := (symOk_spec h).2
          simp only [codeword, length_natBits]; omega
        · rw [ite_eq_right h0]
          rw [Bool.and_eq_true] at h
          have := (symOk_spec h.1).2
          simp only [codeword, List.length_append, length_natBits]; omega
      have := ih (fun x hx => hc x (by simp [hx]))
      rw [List.flatMap_cons, List.length_append, List.length_cons]
      omega
  rw [bodyBits, List.length_append]; omega

/-! ## ブロックの連結 -/

/-- 位置 `p` のビット列 `l` を読むと、展開済みが `out` から `out'` になる。
`k` は消費するブロック数。`last` でなければ、続きのブロックを読む -/
def Block (limit : Nat) (last : Bool) (p : Nat) (l : List Bool) (out out' : ByteArray)
    (k : Nat) : Prop :=
  ∀ (codeFuel fuel : Nat) (rest : List Bool) (res : ByteArray), l.length < codeFuel →
    (if last then rest = [] ∧ res = out'
      else ReadsAt (p + l.length) (inflateBlocks limit codeFuel fuel out') rest res) →
    ReadsAt p (inflateBlocks limit codeFuel (fuel + k) out) (l ++ rest) res

theorem Block.trans {limit : Nat} {last : Bool} {p k1 k2 : Nat} {l1 l2 : List Bool}
    {o o1 o2 : ByteArray} (h1 : Block limit false p l1 o o1 k1)
    (h2 : Block limit last (p + l1.length) l2 o1 o2 k2) :
    Block limit last p (l1 ++ l2) o o2 (k1 + k2) := by
  intro cf fuel rest res hl hk
  rw [List.length_append] at hl
  have e : fuel + (k1 + k2) = fuel + k2 + k1 := by omega
  rw [e, List.append_assoc]
  refine h1 cf (fuel + k2) (l2 ++ rest) res (by omega) ?_
  show ReadsAt (p + l1.length) (inflateBlocks limit cf (fuel + k2) o1) (l2 ++ rest) res
  refine h2 cf fuel rest res (by omega) ?_
  cases last
  · simpa [List.length_append, Nat.add_assoc] using hk
  · exact hk

/-- ハフマン符号のブロック。`header` は表の部分 -/
theorem huff_block (limit : Nat) (last : Bool) (p type : Nat) (htype : type = 1 ∨ type = 2)
    (header : List Bool) (litLen distLen : Array Nat)
    (htables : Reads (if type = 1
        then pure (Huff.build fixedLitLengths, Huff.build fixedDistLengths) else dynamicTables)
      header (Huff.build litLen, Huff.build distLen))
    (hl : codeOk litLen = true) (hd : codeOk distLen = true) (h256 : symOk litLen 256 = true)
    (out : ByteArray) (ts : List Token) (hv : Valid out ts)
    (hc : ∀ t ∈ ts, tokenCoded litLen distLen t = true)
    (hlim : (ts.foldl expandToken out).size ≤ limit) :
    Block limit last p (natBits last.toNat 1 ++ natBits type 2 ++ header ++ bodyBits litLen distLen ts)
      out (ts.foldl expandToken out) 1 := by
  intro cf fuel rest res hlen hk
  have hf : ts.length < cf := by
    have := length_le_body ts hc
    simp only [List.length_append] at hlen
    omega
  have hbody := codes_spec hl hd h256 limit ts out cf hv hc hf hlim
  have hlast : last.toNat < 2 := by cases last <;> decide
  simp only [List.append_assoc] at hk ⊢
  rw [inflateBlocks]
  refine readsAt_bind ((reads_bit _ hlast).readsAt _) ?_
  refine readsAt_bind ((reads_bits type 2 (by omega)).readsAt _) ?_
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have rest_spec : ReadsAt (p + (natBits last.toNat 1).length + (natBits type 2).length
        + header.length)
      (inflateCodes (Huff.build litLen) (Huff.build distLen) limit cf out >>= fun out' =>
        if last.toNat = 1 then pure out' else inflateBlocks limit cf fuel out')
      (bodyBits litLen distLen ts ++ rest) res := by
    refine readsAt_bind (hbody.readsAt _) ?_
    cases last
    · simp only [Bool.toNat_false, Nat.zero_ne_one, ite_false]
      refine (congrArg (fun a => ReadsAt a (inflateBlocks limit cf fuel (ts.foldl expandToken out))
        rest res) ?_).mp hk
      simp only [List.length_append, length_natBits]
      omega
    · obtain ⟨rfl, rfl⟩ := hk
      exact (reads_pure _).readsAt _
  rcases htype with rfl | rfl
  · rw [ite_eq_left rfl] at htables ⊢
    exact readsAt_bind (htables.readsAt _) rest_spec
  · rw [ite_eq_right (by decide)] at htables ⊢
    exact readsAt_bind (htables.readsAt _) rest_spec

/-! ## 無圧縮ブロック -/

theorem reads_readBytes (data : ByteArray) (p n : Nat) (h : p + n ≤ data.size) :
    Reads (readBytes n (data.extract 0 p))
      ((List.range' p n).flatMap fun i => natBits data[i]!.toNat 8) (data.extract 0 (p + n)) := by
  induction n generalizing p with
  | zero => exact reads_pure _
  | succ n ih =>
    rw [List.range'_succ, List.flatMap_cons, readBytes]
    refine reads_bind (reads_bits _ 8 data[p]!.toNat_lt) ?_
    have e : data[p]!.toNat.toUInt8 = data[p]! := by simp
    rw [e, push_extract data p (by omega), show p + (n + 1) = p + 1 + n by omega]
    exact ih (p + 1) (by omega)

theorem readsAt_skipToByte (p : Nat) :
    ReadsAt p skipToByte (natBits 0 ((8 - (p % 8)) % 8)) () := by
  intro s ext hp ha
  have e : (p + 7) / 8 * 8 = p + (natBits 0 ((8 - (p % 8)) % 8)).length := by
    rw [length_natBits]; omega
  refine ⟨?_, ?_⟩
  · show Except.ok (_, ({ s with pos := (s.pos + 7) / 8 * 8 } : Bits)) = _
    rw [hp, e]
  · obtain ⟨t, ht⟩ := ha
    refine ⟨t, ?_⟩
    have := congrArg (List.drop (natBits 0 ((8 - (p % 8)) % 8)).length) ht
    rw [List.append_assoc, List.drop_left] at this
    rw [List.drop_drop, hp] at this
    exact this

/-- 無圧縮ブロック 1 つぶんの、ヘッダより後ろ -/
def storedBits (data : ByteArray) (p n q : Nat) : List Bool :=
  natBits 0 ((8 - (q % 8)) % 8) ++ natBits n 16 ++ natBits (65535 - n) 16 ++
    (List.range' p n).flatMap fun i => natBits data[i]!.toNat 8

theorem stored_block (limit : Nat) (last : Bool) (q p n : Nat) (data : ByteArray)
    (hn : n ≤ 65535) (hp : p + n ≤ data.size) (hlim : p + n ≤ limit) :
    Block limit last q (natBits last.toNat 1 ++ natBits 0 2 ++ storedBits data p n (q + 3))
      (data.extract 0 p) (data.extract 0 (p + n)) 1 := by
  intro cf fuel rest res _ hk
  have hlast : last.toNat < 2 := by cases last <;> decide
  have hsize : (data.extract 0 p).size = p := by simp [ByteArray.size_extract]; omega
  unfold storedBits at hk ⊢
  simp only [List.append_assoc] at hk ⊢
  rw [inflateBlocks]
  refine readsAt_bind ((reads_bit _ hlast).readsAt _) ?_
  refine readsAt_bind ((reads_bits 0 2 (by decide)).readsAt _) ?_
  rw [ite_eq_left rfl, inflateStored, bind_assoc]
  have e3 : q + (natBits last.toNat 1).length + (natBits 0 2).length = q + 3 := by
    simp only [length_natBits]
  rw [e3]
  refine readsAt_bind (readsAt_skipToByte (q + 3)) ?_
  rw [bind_assoc]
  refine readsAt_bind ((reads_bits n 16 (by omega)).readsAt _) ?_
  rw [bind_assoc]
  refine readsAt_bind ((reads_bits (65535 - n) 16 (by omega)).readsAt _) ?_
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  refine readsAt_bind ((reads_readBytes data p n hp).readsAt _) ?_
  cases last
  · simp only [Bool.toNat_false, Nat.zero_ne_one, ite_false]
    refine (congrArg (fun a => ReadsAt a (inflateBlocks limit cf fuel (data.extract 0 (p + n)))
      rest res) ?_).mp hk
    simp only [List.length_append, length_natBits]
    omega
  · obtain ⟨rfl, rfl⟩ := hk
    exact (reads_pure _).readsAt _

/-- 書いた内容を読むとブロックとして展開される -/
def Emits (limit : Nat) (last : Bool) (w w' : Writer) (out out' : ByteArray) (bound : Nat) :
    Prop :=
  ∃ l k, Writes w w' l ∧ Block limit last w.toBits.length l out out' k ∧ k ≤ l.length ∧
    l.length ≤ bound

theorem Emits.mono {limit : Nat} {last : Bool} {w w' : Writer} {o o' : ByteArray} {b b' : Nat}
    (h : Emits limit last w w' o o' b) (hb : b ≤ b') : Emits limit last w w' o o' b' := by
  obtain ⟨l, k, h1, h2, h3, h4⟩ := h
  exact ⟨l, k, h1, h2, h3, Nat.le_trans h4 hb⟩

theorem Emits.trans {limit : Nat} {last : Bool} {w w1 w2 : Writer} {o o1 o2 : ByteArray}
    {n1 n2 : Nat} (h1 : Emits limit false w w1 o o1 n1) (h2 : Emits limit last w1 w2 o1 o2 n2) :
    Emits limit last w w2 o o2 (n1 + n2) := by
  obtain ⟨l1, k1, a1, b1, c1, d1⟩ := h1
  obtain ⟨l2, k2, a2, b2, c2, d2⟩ := h2
  refine ⟨l1 ++ l2, k1 + k2, a1.trans a2, b1.trans ?_, by rw [List.length_append]; omega,
    by rw [List.length_append]; omega⟩
  have e : w1.toBits.length = w.toBits.length + l1.length := by rw [a1.1, List.length_append]
  rwa [e] at b2

theorem writeBytes_eq (data : ByteArray) (p n : Nat) (w : Writer) :
    writeBytes data p n w = (List.range' p n).foldl (fun w i => w.put data[i]!.toNat 8) w := by
  induction n generalizing p w with
  | zero => rfl
  | succ n ih => rw [writeBytes, ih, List.range'_succ, List.foldl_cons]

/-- 無圧縮ブロック 1 つを書く部分 -/
theorem emits_stored_one (limit : Nat) (last : Bool) (data : ByteArray) (p n : Nat)
    (hn : n ≤ 65535) (hp : p + n ≤ data.size) (hlim : p + n ≤ limit)
    (w : Writer) (hw : w.Ok) (hwn : w.n < 8) :
    Emits limit last w
      (writeBytes data p n
        ((w.put last.toNat 1 |>.put 0 2).align.put n 16 |>.put (65535 - n) 16))
      (data.extract 0 p) (data.extract 0 (p + n)) (8 * n + 42) := by
  have hlast : last.toNat < 2 ^ 1 := by cases last <;> decide
  have a := put_writes hw last.toNat 1 hlast
  have b := a.trans (put_writes a.2.1 0 2 (by decide))
  have c := b.trans (align_writes b.2.1 b.2.2.1).1
  have d := c.trans (put_writes c.2.1 n 16 (by omega))
  have e := d.trans (put_writes d.2.1 (65535 - n) 16 (by omega))
  have f := e.trans (foldl_writes (fun w i => w.put data[i]!.toNat 8)
    (fun i => natBits data[i]!.toNat 8) (List.range' p n)
    (fun i _ w hw _ => put_writes hw _ 8 data[i]!.toNat_lt) _ e.2.1 e.2.2.1)
  -- 揃える前の位置は、書き始めの 3 ビット後ろ
  have hpos : (w.put last.toNat 1 |>.put 0 2).n = (w.toBits.length + 3) % 8 := by
    have h1 := toBits_mod b.2.2.1
    have h2 : (w.put last.toNat 1 |>.put 0 2).toBits.length = w.toBits.length + 3 := by
      rw [b.1]; simp [List.length_append]
    omega
  rw [writeBytes_eq]
  have hdata : ((List.range' p n).flatMap fun i => natBits data[i]!.toNat 8).length = 8 * n := by
    have (q m : Nat) : ((List.range' q m).flatMap fun i => natBits data[i]!.toNat 8).length
        = 8 * m := by
      induction m generalizing q with
      | zero => rfl
      | succ m ih =>
        rw [List.range'_succ, List.flatMap_cons, List.length_append, length_natBits, ih]; omega
    exact this p n
  refine ⟨_, 1, f, ?_, by simp only [List.length_append, length_natBits]; omega,
    by simp only [List.length_append, length_natBits, hdata]; omega⟩
  have := stored_block limit last w.toBits.length p n data hn hp hlim
  unfold storedBits at this
  rw [← hpos] at this
  simpa only [List.append_assoc] using this

theorem writeStored_emits (limit : Nat) (last : Bool) (data : ByteArray) (p to_ : Nat)
    (hp : p ≤ to_) (ht : to_ ≤ data.size) (hlim : to_ ≤ limit)
    (w : Writer) (hw : w.Ok) (hwn : w.n < 8) :
    Emits limit last w (writeStored data last.toNat p to_ w)
      (data.extract 0 p) (data.extract 0 to_)
      (8 * (to_ - p) + 42 * ((to_ - p) / 65535 + 1)) := by
  induction h : to_ - p using Nat.strongRecOn generalizing p w with
  | ind d ih =>
    rw [writeStored]
    by_cases hmore : p + min 65535 (to_ - p) < to_
    · rw [ite_eq_left hmore, ite_eq_right (show ¬ p + min 65535 (to_ - p) = to_ by omega)]
      have h1 := emits_stored_one limit false data p (min 65535 (to_ - p)) (by omega) (by omega)
        (by omega) w hw hwn
      obtain ⟨l, k, a, b, c, e⟩ := h1
      refine (Emits.trans ⟨l, k, a, b, c, e⟩
        (ih (to_ - (p + min 65535 (to_ - p))) (by omega) _ (by omega) _ a.2.1 a.2.2.1 rfl)).mono ?_
      omega
    · have e : p + min 65535 (to_ - p) = to_ := by omega
      rw [ite_eq_right hmore, ite_eq_left e]
      have := emits_stored_one limit last data p (min 65535 (to_ - p)) (by omega) (by omega)
        (by omega) w hw hwn
      rw [e] at this
      exact this.mono (by omega)

/-! ## 見積もりのビット数は、実際に書くビット数と等しい -/

theorem foldl_add {α : Type} (f : α → Nat) (l : List α) (a : Nat) :
    l.foldl (fun n x => n + f x) a = a + (l.map f).sum := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]; omega

theorem length_codeword (lengths : Array Nat) (s : Nat) :
    (codeword lengths s).length = lengths[s]! := length_natBits _ _

theorem length_bodyBits (litLen distLen : Array Nat) (ts : Array Token) :
    (bodyBits litLen distLen ts.toList).length = bodyCost litLen distLen ts := by
  let code : Token → Nat := fun t => if t.back = 0 then litLen[t.len]!
    else litLen[257 + codeFor lenBase t.len]! + distLen[codeFor distBase t.back]!
  let extra : Token → Nat := fun t => if t.back = 0 then 0
    else lenExtra[codeFor lenBase t.len]! + distExtra[codeFor distBase t.back]!
  have h1 : extraCost ts = (ts.toList.map extra).sum := by
    have e : (fun (n : Nat) (t : Token) => if t.back = 0 then n
        else n + lenExtra[codeFor lenBase t.len]! + distExtra[codeFor distBase t.back]!)
        = fun n t => n + extra t := by
      funext n t; simp only [extra]; split <;> omega
    rw [extraCost, ← Array.foldl_toList, e, foldl_add, Nat.zero_add]
  have h2 : bodyCost litLen distLen ts
      = extraCost ts + litLen[256]! + (ts.toList.map code).sum := by
    have e : (fun (n : Nat) (t : Token) => if t.back = 0 then n + litLen[t.len]!
        else n + litLen[257 + codeFor lenBase t.len]! + distLen[codeFor distBase t.back]!)
        = fun n t => n + code t := by
      funext n t; simp only [code]; split <;> omega
    rw [bodyCost, ← Array.foldl_toList, e, foldl_add]
  have h3 (l : List Token) : (l.flatMap (tokenBits litLen distLen)).length
      = (l.map code).sum + (l.map extra).sum := by
    induction l with
    | nil => rfl
    | cons t l ih =>
      have ht : (tokenBits litLen distLen t).length = code t + extra t := by
        simp only [tokenBits, code, extra]
        split <;> simp only [List.length_append, length_natBits, length_codeword] <;> omega
      rw [List.flatMap_cons, List.length_append, ih, ht]
      simp only [List.map_cons, List.sum_cons]; omega
  rw [bodyBits, List.length_append, length_codeword, h3, h2, h1]; omega

/-! ## 動的ハフマンの表 -/

theorem reads_codeLengths (codeLen : Array Nat) (n i : Nat) (acc : Array Nat)
    (h : ∀ j ∈ List.range' i n, codeLen[codeOrder[j]!]! < 8) :
    Reads (readCodeLengths n i acc)
      ((List.range' i n).flatMap fun j => natBits codeLen[codeOrder[j]!]! 3)
      ((List.range' i n).foldl (fun a j => a.set! codeOrder[j]! codeLen[codeOrder[j]!]!) acc) := by
  induction n generalizing i acc with
  | zero => exact reads_pure _
  | succ n ih =>
    rw [List.range'_succ, List.flatMap_cons, List.foldl_cons, readCodeLengths]
    refine reads_bind (reads_bits _ 3 (h i (by rw [List.range'_succ]; simp))) ?_
    exact ih (i + 1) _ (fun j hj => h j (by rw [List.range'_succ]; exact List.mem_cons_of_mem _ hj))

/-- (記号, 追加ビットの値, 追加ビット数) 1 つぶんのビット列 -/
def runBits (codeLen : Array Nat) (r : Nat × Nat × Nat) : List Bool :=
  codeword codeLen r.1 ++ natBits r.2.1 r.2.2

theorem stepRun_size {acc next : Array Nat} {s v : Nat} (h : stepRun acc s v = some next) :
    acc.size < next.size := by
  unfold stepRun at h
  repeat' split at h
  all_goals
    first
      | contradiction
      | (injection h with h; subst h
         simp only [Array.size_push, Array.size_append, Array.size_replicate]; omega)

theorem runs_spec {codeLen expected : Array Nat} (hc : codeOk codeLen = true)
    (runs : List (Nat × Nat × Nat)) (acc : Array Nat)
    (h : runsOk codeLen expected runs acc = true) :
    (∀ fuel, runs.length ≤ fuel →
      Reads (readLengths (Huff.build codeLen) expected.size fuel acc)
        (runs.flatMap (runBits codeLen)) expected) ∧
    acc.size + runs.length ≤ expected.size ∧
    (∀ r ∈ runs, symOk codeLen r.1 = true ∧ r.2.1 < 2 ^ r.2.2) := by
  induction runs generalizing acc with
  | nil =>
    have e : acc = expected := by simpa [runsOk] using h
    subst e
    refine ⟨fun fuel _ => ?_, by simp, by simp⟩
    cases fuel with
    | zero => exact reads_pure _
    | succ fuel =>
      rw [readLengths, ite_eq_right (Nat.lt_irrefl _)]
      exact reads_pure _
  | cons r rest ih =>
    obtain ⟨s, v, n⟩ := r
    rw [runsOk] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨hsize, hsym⟩, hn⟩, hv⟩, hstep⟩ := h
    split at hstep
    · rename_i next hnext
      obtain ⟨i1, i2, i3⟩ := ih next hstep
      have hgrow := stepRun_size hnext
      refine ⟨fun fuel hf => ?_, by simp only [List.length_cons]; omega, ?_⟩
      · obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
        rw [List.flatMap_cons, readLengths, ite_eq_left hsize]
        unfold runBits
        rw [List.append_assoc]
        refine reads_bind (decode_of_ok hc hsym) ?_
        subst hn
        refine reads_bind (reads_bits _ _ hv) ?_
        rw [hnext]
        exact i1 f (by simp at hf; omega)
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨hsym, hv⟩
        · exact i3 x hx
    · contradiction

/-- 表の部分のビット列 -/
def tableBits (p : Plan) : List Bool :=
  natBits (p.litLen.size - 257) 5 ++ natBits (p.distLen.size - 1) 5 ++ natBits (p.ncode - 4) 4 ++
    ((List.range' 0 p.ncode).flatMap fun i => natBits p.codeLen[codeOrder[i]!]! 3) ++
    p.runs.flatMap (runBits p.codeLen)

theorem writeRun_writes {codeLen : Array Nat} (hc : codeOk codeLen = true) {r : Nat × Nat × Nat}
    (hs : symOk codeLen r.1 = true) (hv : r.2.1 < 2 ^ r.2.2) {w : Writer} (hw : w.Ok) :
    Writes w (writeRun (canonical codeLen) codeLen w r) (runBits codeLen r) := by
  have x := put_code hc hs hw
  exact x.trans (put_writes x.2.1 _ _ hv)

theorem writeTables_writes (p : Plan) (hcc : codeOk p.codeLen = true)
    (h2 : p.litLen.size - 257 < 2 ^ 5) (h4 : p.distLen.size - 1 < 2 ^ 5) (h6 : p.ncode - 4 < 2 ^ 4)
    (h7 : ∀ j ∈ List.range' 0 p.ncode, p.codeLen[codeOrder[j]!]! < 8)
    (r3 : ∀ r ∈ p.runs, symOk p.codeLen r.1 = true ∧ r.2.1 < 2 ^ r.2.2)
    (w : Writer) (hw : w.Ok) (hn : w.n < 8) : Writes w (writeTables w p) (tableBits p) := by
  have header : ∀ w : Writer, w.Ok → w.n < 8 → Writes w
      (w.put (p.litLen.size - 257) 5 |>.put (p.distLen.size - 1) 5 |>.put (p.ncode - 4) 4)
      (natBits (p.litLen.size - 257) 5 ++ natBits (p.distLen.size - 1) 5
        ++ natBits (p.ncode - 4) 4) := by
    intro w hw _
    have a := put_writes hw _ 5 h2
    have b := a.trans (put_writes a.2.1 _ 5 h4)
    exact b.trans (put_writes b.2.1 _ 4 h6)
  have lengths := fun (w : Writer) (hw : w.Ok) (hn : w.n < 8) =>
    foldl_writes (fun w i => w.put p.codeLen[codeOrder[i]!]! 3)
      (fun i => natBits p.codeLen[codeOrder[i]!]! 3) (List.range' 0 p.ncode)
      (fun i hi w hw _ => put_writes hw _ 3 (h7 i hi)) w hw hn
  have runs := fun (w : Writer) (hw : w.Ok) (hn : w.n < 8) =>
    foldl_writes (writeRun (canonical p.codeLen) p.codeLen) (runBits p.codeLen) p.runs
      (fun r hr w hw _ => writeRun_writes hcc (r3 r hr).1 (r3 r hr).2 hw) w hw hn
  have a := header w hw hn
  have b := a.trans (lengths _ a.2.1 a.2.2.1)
  have c := b.trans (runs _ b.2.1 b.2.2.1)
  unfold writeTables tableBits
  dsimp only
  exact c

/-- 検査を通った表は、書くと展開側で同じ表になる -/
theorem plan_spec (p : Plan) (ts : Array Token) (h : planOk p ts = true) :
    (∀ w : Writer, w.Ok → w.n < 8 → Writes w (writeTables w p) (tableBits p)) ∧
    Reads dynamicTables (tableBits p) (Huff.build p.litLen, Huff.build p.distLen) ∧
    codeOk p.litLen = true ∧ codeOk p.distLen = true ∧ symOk p.litLen 256 = true ∧
    (∀ t ∈ ts.toList, tokenCoded p.litLen p.distLen t = true) := by
  unfold planOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, hcc⟩, hcl⟩, hcd⟩, h256⟩, hts⟩,
    hruns⟩ := h
  have h7' : ∀ j ∈ List.range' 0 p.ncode, p.codeLen[codeOrder[j]!]! < 8 := fun j hj =>
    of_decide_eq_true (List.all_eq_true.mp h7 j hj)
  obtain ⟨r1, r2, r3⟩ := runs_spec hcc p.runs #[] hruns
  rw [← Array.all_toList] at hts
  refine ⟨?_, ?_, hcl, hcd, h256, List.all_eq_true.mp hts⟩
  · exact fun w hw hn => writeTables_writes p hcc (by omega) (by omega) (by omega) h7' r3 w hw hn
  · unfold dynamicTables tableBits
    simp only [List.append_assoc]
    refine reads_bind (reads_bits _ 5 (by omega)) ?_
    refine reads_bind (reads_bits _ 5 (by omega)) ?_
    refine reads_bind (reads_bits _ 4 (by omega)) ?_
    have e1 : p.litLen.size - 257 + 257 = p.litLen.size := by omega
    have e2 : p.distLen.size - 1 + 1 = p.distLen.size := by omega
    have e3 : p.ncode - 4 + 4 = p.ncode := by omega
    simp only [e1, e2, e3]
    refine reads_bind (reads_codeLengths p.codeLen p.ncode 0 _ h7') ?_
    rw [h8]
    have esize : p.litLen.size + p.distLen.size = (p.litLen ++ p.distLen).size := by simp
    rw [← List.append_nil (p.runs.flatMap _), esize]
    refine reads_bind (r1 _ (by simp at r2; omega)) ?_
    rw [ite_eq_right (by simp)]
    have x1 : (p.litLen ++ p.distLen).extract 0 p.litLen.size = p.litLen := by
      simp [Array.extract_append]
    have x2 : (p.litLen ++ p.distLen).extract p.litLen.size (p.litLen ++ p.distLen).size
        = p.distLen := by
      simp [Array.extract_append]
    rw [x1, x2]
    exact reads_pure _

theorem length_tableBits (p : Plan) : (tableBits p).length = headerCost p := by
  have h1 (q m : Nat) :
      ((List.range' q m).flatMap fun i => natBits p.codeLen[codeOrder[i]!]! 3).length = 3 * m := by
    induction m generalizing q with
    | zero => rfl
    | succ m ih =>
      rw [List.range'_succ, List.flatMap_cons, List.length_append, length_natBits, ih]; omega
  have h2 (l : List (Nat × Nat × Nat)) : (l.flatMap (runBits p.codeLen)).length
      = (l.map fun r => p.codeLen[r.1]! + r.2.2).sum := by
    induction l with
    | nil => rfl
    | cons r l ih =>
      rw [List.flatMap_cons, List.length_append, ih, runBits, List.length_append,
        length_codeword, length_natBits, List.map_cons, List.sum_cons]
  have e : (fun (n : Nat) (r : Nat × Nat × Nat) => n + p.codeLen[r.1]! + r.2.2)
      = fun n r => n + (p.codeLen[r.1]! + r.2.2) := by
    funext n r; omega
  unfold tableBits headerCost
  rw [e, foldl_add]
  simp only [List.length_append, length_natBits, h1, h2]

/-! ## ブロックを書く -/

theorem fixed_coded {out : ByteArray} {t : Token} (ht : TokenOk out t) :
    tokenCoded fixedLitLengths fixedDistLengths t = true := by
  unfold TokenOk at ht
  unfold tokenCoded
  split <;> rename_i h0
  · rw [ite_eq_left h0] at ht
    exact symOk_fixedLit _ (List.mem_range.mpr (by omega))
  · rw [ite_eq_right h0] at ht
    obtain ⟨l1, _, _⟩ := lenCode_ok t.len (by rw [List.mem_range'_1]; omega)
    obtain ⟨d1, _, _⟩ := distCode_ok t.back (by rw [List.mem_range'_1]; omega)
    rw [Bool.and_eq_true]
    exact ⟨symOk_fixedLit _ (List.mem_range.mpr (by omega)),
      symOk_fixedDist _ (List.mem_range.mpr d1)⟩

theorem valid_fixed_coded (ts : List Token) (out : ByteArray) (hv : Valid out ts) :
    ∀ t ∈ ts, tokenCoded fixedLitLengths fixedDistLengths t = true := by
  induction ts generalizing out with
  | nil => simp
  | cons x xs ih =>
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact fixed_coded hv.1
    · exact ih _ hv.2 t ht

/-- 固定ハフマンのブロック -/
theorem emits_fixed (limit : Nat) (last : Bool) (out : ByteArray) (ts : Array Token)
    (hv : Valid out ts.toList) (hlim : (ts.toList.foldl expandToken out).size ≤ limit)
    (w : Writer) (hw : w.Ok) (hn : w.n < 8) :
    Emits limit last w
      (writeBody (w.put last.toNat 1 |>.put 1 2) fixedLitLengths fixedDistLengths ts)
      out (ts.toList.foldl expandToken out)
      (3 + bodyCost fixedLitLengths fixedDistLengths ts) := by
  have hlast : last.toNat < 2 ^ 1 := by cases last <;> decide
  have h256 : symOk fixedLitLengths 256 = true := symOk_fixedLit 256 (by simp)
  have hc := valid_fixed_coded ts.toList out hv
  have a := put_writes hw last.toNat 1 hlast
  have b := a.trans (put_writes a.2.1 1 2 (by decide))
  have c := b.trans
    (writeBody_writes check_fixedLit check_fixedDist h256 hv hc b.2.1 b.2.2.1)
  have blk := huff_block limit last w.toBits.length 1 (Or.inl rfl) [] fixedLitLengths
    fixedDistLengths (reads_pure _) check_fixedLit check_fixedDist h256 out ts.toList hv hc hlim
  rw [List.append_nil] at blk
  exact ⟨_, 1, c, blk, by simp only [List.length_append, length_natBits]; omega,
    by simp only [List.length_append, length_natBits, length_bodyBits]; omega⟩

/-- 動的ハフマンのブロック -/
theorem emits_dynamic (limit : Nat) (last : Bool) (out : ByteArray) (ts : Array Token)
    (p : Plan) (hp : planOk p ts = true)
    (hv : Valid out ts.toList) (hlim : (ts.toList.foldl expandToken out).size ≤ limit)
    (w : Writer) (hw : w.Ok) (hn : w.n < 8) :
    Emits limit last w
      (writeBody (writeTables (w.put last.toNat 1 |>.put 2 2) p) p.litLen p.distLen ts)
      out (ts.toList.foldl expandToken out)
      (3 + (headerCost p + bodyCost p.litLen p.distLen ts)) := by
  have hlast : last.toNat < 2 ^ 1 := by cases last <;> decide
  obtain ⟨hwt, hrt, hcl, hcd, h256, hc⟩ := plan_spec p ts hp
  have a := put_writes hw last.toNat 1 hlast
  have b := a.trans (put_writes a.2.1 2 2 (by decide))
  have c := b.trans (hwt _ b.2.1 b.2.2.1)
  have d := c.trans (writeBody_writes hcl hcd h256 hv hc c.2.1 c.2.2.1)
  have blk := huff_block limit last w.toBits.length 2 (Or.inr rfl) (tableBits p) p.litLen p.distLen
    hrt hcl hcd h256 out ts.toList hv hc hlim
  exact ⟨_, 1, d, blk, by simp only [List.length_append, length_natBits]; omega,
    by simp only [List.length_append, length_natBits, length_tableBits, length_bodyBits]; omega⟩

theorem writeBlock_emits (limit : Nat) (last : Bool) (data : ByteArray) (ts : Array Token)
    (from_ to_ : Nat) (hft : from_ ≤ to_) (ht : to_ ≤ data.size) (hlim : to_ ≤ limit)
    (hv : Valid (data.extract 0 from_) ts.toList)
    (hexp : ts.toList.foldl expandToken (data.extract 0 from_) = data.extract 0 to_)
    (w : Writer) (hw : w.Ok) (hn : w.n < 8) :
    Emits limit last w (writeBlock w data ts from_ to_ last.toNat)
      (data.extract 0 from_) (data.extract 0 to_)
      (8 * (to_ - from_) + 43 * ((to_ - from_) / 65535 + 1)) := by
  have hsize : (ts.toList.foldl expandToken (data.extract 0 from_)).size ≤ limit := by
    rw [hexp, ByteArray.size_extract]; omega
  have stored := (writeStored_emits limit last data from_ to_ hft ht hlim w hw hn).mono
    (b' := 8 * (to_ - from_) + 43 * ((to_ - from_) / 65535 + 1)) (by omega)
  unfold writeBlock
  dsimp only
  split
  · exact stored
  · rename_i h1
    split
    · rename_i hcond
      rw [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rw [← hexp]
      have hp := hcond.2
      rw [Bool.and_eq_true] at hp
      exact (emits_dynamic limit last _ ts _ hp.1 hv hsize w hw hn).mono (by omega)
    · split
      · exact stored
      · rw [← hexp]
        exact (emits_fixed limit last _ ts hv hsize w hw hn).mono (by omega)

/-! ## ブロックの列 -/

theorem valid_append (out : ByteArray) (a b : List Token) (h : Valid out (a ++ b)) :
    Valid out a ∧ Valid (a.foldl expandToken out) b := by
  induction a generalizing out with
  | nil => exact ⟨trivial, h⟩
  | cons x xs ih =>
    obtain ⟨h1, h2⟩ := ih _ h.2
    exact ⟨⟨h.1, h1⟩, h2⟩

/-- 展開は後ろに足すだけなので、展開済みの部分は変わらない -/
theorem copyBack_prefix (out : ByteArray) (back len : Nat) :
    out.data.toList <+: (copyBack out back len).data.toList := by
  induction len generalizing out with
  | zero => exact List.prefix_rfl
  | succ len ih =>
    rw [copyBack]
    exact List.IsPrefix.trans (by simp [ByteArray.push]) (ih _)

theorem foldl_prefix (ts : List Token) (out : ByteArray) :
    out.data.toList <+: (ts.foldl expandToken out).data.toList := by
  induction ts generalizing out with
  | nil => exact List.prefix_rfl
  | cons t ts ih =>
    refine List.IsPrefix.trans ?_ (ih _)
    unfold expandToken
    split
    · simp [ByteArray.push]
    · exact copyBack_prefix _ _ _

theorem eq_extract_of_prefix (a data : ByteArray) (h : a.data.toList <+: data.data.toList) :
    a = data.extract 0 a.size := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]
  simpa using List.prefix_iff_eq_take.mp h

theorem foldl_tokenSize (l : List Token) (a : Nat) :
    l.foldl (fun n t => n + tokenSize t) a = a + (l.map tokenSize).sum := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]; omega

theorem deflateBlocks_emits (limit : Nat) (data : ByteArray) (hlim : data.size ≤ limit)
    (tokens : Array Token) (start from_ : Nat) (hf : from_ ≤ data.size)
    (hv : Valid (data.extract 0 from_) (tokens.toList.drop start))
    (hexp : (tokens.toList.drop start).foldl expandToken (data.extract 0 from_) = data)
    (w : Writer) (hw : w.Ok) (hn : w.n < 8) :
    Emits limit true w (deflateBlocks data tokens start from_ w) (data.extract 0 from_) data
      (8 * (data.size - from_)
        + 43 * ((data.size - from_) / 65535 + (tokens.size - start) / blockTokens + 1)) := by
  induction h : tokens.size - start using Nat.strongRecOn generalizing start from_ w with
  | ind d ih =>
    -- このブロックと残りを、トークンのリストの上で表す
    have hchunkList : (tokens.extract start (start + blockTokens)).toList
        = (tokens.toList.drop start).take blockTokens := by
      rw [Array.toList_extract, List.extract_eq_take_drop, Nat.add_sub_cancel_left]
    have hrestList : (tokens.toList.drop start).drop blockTokens
        = tokens.toList.drop (start + blockTokens) := by rw [List.drop_drop]
    have hto : (tokens.extract start (start + blockTokens)).foldl (fun n t => n + tokenSize t) from_
        = from_ + (((tokens.toList.drop start).take blockTokens).map tokenSize).sum := by
      rw [← Array.foldl_toList, hchunkList, foldl_tokenSize]
    generalize hts : tokens.toList.drop start = ts at hv hexp hchunkList hrestList hto
    have hsplit := List.take_append_drop blockTokens ts
    have hv' := valid_append _ (ts.take blockTokens) (ts.drop blockTokens) (by rwa [hsplit])
    have hexp' : (ts.drop blockTokens).foldl expandToken
        ((ts.take blockTokens).foldl expandToken (data.extract 0 from_)) = data := by
      rw [← List.foldl_append, hsplit, hexp]
    have hp := foldl_prefix (ts.drop blockTokens)
      ((ts.take blockTokens).foldl expandToken (data.extract 0 from_))
    rw [hexp'] at hp
    have hsize : ((ts.take blockTokens).foldl expandToken (data.extract 0 from_)).size
        = from_ + ((ts.take blockTokens).map tokenSize).sum := by
      rw [foldl_size, ByteArray.size_extract]; omega
    have hchunk : (ts.take blockTokens).foldl expandToken (data.extract 0 from_)
        = data.extract 0 (from_ + ((ts.take blockTokens).map tokenSize).sum) := by
      rw [← hsize]; exact eq_extract_of_prefix _ _ hp
    have hle : from_ + ((ts.take blockTokens).map tokenSize).sum ≤ data.size := by
      have := hp.length_le
      simp only [Array.length_toList, ByteArray.size_data] at this
      omega
    rw [deflateBlocks]
    rw [hto]
    by_cases hlast : tokens.size ≤ start + blockTokens
    · rw [ite_eq_left hlast]
      have e : ts.drop blockTokens = [] := by
        rw [hrestList]; exact List.drop_eq_nil_of_le (by simpa using hlast)
      have hend : data.extract 0 (from_ + ((ts.take blockTokens).map tokenSize).sum) = data := by
        rw [← hchunk]; rw [e] at hexp'; exact hexp'
      have := writeBlock_emits limit true data (tokens.extract start (start + blockTokens)) from_
        (from_ + ((ts.take blockTokens).map tokenSize).sum) (by omega) hle (by omega)
        (by rw [hchunkList]; exact hv'.1) (by rw [hchunkList]; exact hchunk) w hw hn
      rw [hend] at this
      refine this.mono ?_
      generalize d / blockTokens = q
      omega
    · rw [ite_eq_right hlast]
      have h1 := writeBlock_emits limit false data (tokens.extract start (start + blockTokens)) from_
        (from_ + ((ts.take blockTokens).map tokenSize).sum) (by omega) hle (by omega)
        (by rw [hchunkList]; exact hv'.1) (by rw [hchunkList]; exact hchunk) w hw hn
      obtain ⟨l, k, a, b, c, e⟩ := h1
      have hq : d / blockTokens = (tokens.size - (start + blockTokens)) / blockTokens + 1 := by
        rw [← h]; simp only [blockTokens] at hlast ⊢; omega
      refine (Emits.trans (n2 := 8 * (data.size
          - (from_ + ((ts.take blockTokens).map tokenSize).sum))
          + 43 * ((data.size - (from_ + ((ts.take blockTokens).map tokenSize).sum)) / 65535
            + (tokens.size - (start + blockTokens)) / blockTokens + 1))
        ⟨l, k, a, b, c, e⟩ ?_).mono (by rw [hq]; omega)
      rw [hchunk, hrestList] at hv' hexp'
      exact ih (tokens.size - (start + blockTokens)) (by simp only [blockTokens] at hlast ⊢; omega)
        (start + blockTokens) _ hle hv'.2 hexp' _ a.2.1 a.2.2.1 rfl

/-! ## zlib の枠 -/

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

/-- zlib の枠。中身の DEFLATE がブロックとして展開できれば、全体が往復する -/
theorem zlib_roundtrip (data : ByteArray) (limit : Nat) (w' : Writer) {bound : Nat}
    (h : Emits limit true { out := ByteArray.empty.push 0x78 |>.push 0x9c } w' .empty data
      bound) :
    decompress (pushBe32 w'.align.out (adler32 data)) limit = .ok data := by
  let w0 : Writer := { out := ByteArray.empty.push 0x78 |>.push 0x9c }
  let w := w'.align
  let z := pushBe32 w.out (adler32 data)
  have hbits0 : w0.toBits = byteBits [0x78, 0x9c] := by rfl
  obtain ⟨l, k, a, blk, hk, _⟩ := h
  have al := align_writes a.2.1 a.2.2.1
  have all := a.trans al.1
  obtain ⟨pad, hpad, hpadEq⟩ : ∃ pad, pad < 8 ∧ (8 - w'.n) % 8 = pad :=
    ⟨_, Nat.mod_lt _ (by omega), rfl⟩
  have hbits' : dataBits w.out = byteBits [0x78, 0x9c] ++ l ++ natBits 0 pad := by
    have h := all.1
    have e : w.toBits = dataBits w.out := by
      show byteBits w.out.data.toList ++ natBits w.acc w.n = byteBits w.out.data.toList
      rw [show w.n = 0 from al.2]; simp [natBits]
    rw [e, hbits0, hpadEq] at h
    rw [h, List.append_assoc]
  -- 先頭の 2 バイトと長さ
  obtain ⟨tail, htail⟩ := all.2.2.2
  have hbytes : z.data.toList = (0x78 : UInt8) :: (0x9c : UInt8) :: (tail ++
      [(adler32 data >>> 24).toUInt8, (adler32 data >>> 16).toUInt8,
       (adler32 data >>> 8).toUInt8, (adler32 data).toUInt8]) := by
    have : w.out.data.toList = (0x78 : UInt8) :: (0x9c : UInt8) :: tail := by
      rw [show w = w'.align from rfl, ← htail]
      rfl
    simp [z, pushBe32, ByteArray.push, this]
  have hsize : z.size = w.out.size + 4 := by
    simp [z, pushBe32, ByteArray.size_push]
  have hlen : 8 * w.out.size = 16 + l.length + pad := by
    have := congrArg List.length hbits'
    rw [dataBits, length_byteBits] at this
    simp only [List.length_append, length_byteBits, length_natBits, List.length_cons,
      List.length_nil, Array.length_toList] at this
    exact this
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
  have hat : At { data := z, pos := 16 } (l ++ (natBits 0 pad ++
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
      = .ok (data, { data := z, pos := 16 + l.length }) := by
    have hb := blk (z.size * 8 + 1) (z.size * 8 + 1 - k) [] data (by omega) ⟨rfl, rfl⟩
    have e : z.size * 8 + 1 - k + k = z.size * 8 + 1 := by omega
    rw [e, List.append_nil] at hb
    have hw0 : w0.toBits.length = 16 := by rw [hbits0, length_byteBits]; rfl
    exact (hb { data := z, pos := 16 } _ hw0.symm hat).1.trans (by rw [hw0])
  have htailpos : (16 + l.length + 7) / 8 = w.out.size := by omega
  have hadler : be32 z w.out.size = (adler32 data).toNat := be32_pushBe32 _ _
  show decompress z limit = .ok data
  unfold decompress
  rw [ite_eq_right (by omega), h0, h1]
  simp only [StateT.run, bind, Except.bind, pure, Except.pure]
  rw [ite_eq_right (by decide), hrun]
  dsimp only
  rw [htailpos, ite_eq_right (by omega), ite_eq_right (by simp [hadler])]

theorem foldl_tokenize (data : ByteArray) :
    (tokenize data).toList.foldl expandToken .empty = data := by
  rw [Array.foldl_toList]; exact expand_tokenize data

/-- `compress` したものを展開すると、元のデータに戻る -/
theorem decompress_compress (data : ByteArray) (limit : Nat) (hl : data.size ≤ limit) :
    decompress (compress data) limit = .ok data := by
  have e0 : data.extract 0 0 = ByteArray.empty := by simp
  have := deflateBlocks_emits limit data hl (tokenize data) 0 0 (Nat.zero_le _)
    (by rw [e0, List.drop_zero]; exact valid_tokenize data)
    (by rw [e0, List.drop_zero]; exact foldl_tokenize data)
    { out := ByteArray.empty.push 0x78 |>.push 0x9c } (Nat.two_pow_pos 0) (by decide)
  rw [e0] at this
  exact zlib_roundtrip data limit _ this

theorem count_le_sum (ts : List Token) (out : ByteArray) (hv : Valid out ts) :
    ts.length ≤ (ts.map tokenSize).sum := by
  induction ts generalizing out with
  | nil => simp
  | cons t ts ih =>
    have h1 : 1 ≤ tokenSize t := by
      have := hv.1
      unfold TokenOk at this
      unfold tokenSize
      split at this <;> rename_i h0
      · rw [ite_eq_left h0]; omega
      · rw [ite_eq_right h0]; omega
    have h2 := ih _ hv.2
    rw [List.length_cons, List.map_cons, List.sum_cons]; omega

/-- `compress` の結果は、無圧縮で入れた大きさ（元の大きさ＋ブロックごとのヘッダ＋zlib の枠）を
超えない。縮まないデータでも、数バイトずつしか増えない -/
theorem compress_size_le (data : ByteArray) :
    (compress data).size ≤ data.size + 6 * (data.size / 65535 + data.size / 16384 + 1) + 6 := by
  have e0 : data.extract 0 0 = ByteArray.empty := by simp
  have h := deflateBlocks_emits data.size data (Nat.le_refl _) (tokenize data) 0 0 (Nat.zero_le _)
    (by rw [e0, List.drop_zero]; exact valid_tokenize data)
    (by rw [e0, List.drop_zero]; exact foldl_tokenize data)
    { out := ByteArray.empty.push 0x78 |>.push 0x9c } (Nat.two_pow_pos 0) (by decide)
  obtain ⟨l, _, a, _, _, hb⟩ := h
  have hcount : (tokenize data).size ≤ data.size := by
    have h1 := count_le_sum _ _ (valid_tokenize data)
    have h2 := congrArg ByteArray.size (foldl_tokenize data)
    rw [foldl_size, ByteArray.size_empty] at h2
    rw [Array.length_toList] at h1
    omega
  have al := align_writes a.2.1 a.2.2.1
  have all := a.trans al.1
  unfold compress
  dsimp only
  generalize hw : deflateBlocks data (tokenize data) 0 0
    { out := ByteArray.empty.push 0x78 |>.push 0x9c } = w' at all al ⊢
  have hlen := congrArg List.length all.1
  have h16 : ({ out := ByteArray.empty.push 0x78 |>.push 0x9c } : Writer).toBits.length = 16 := rfl
  have hn : w'.align.toBits.length = 8 * w'.align.out.size := by
    rw [Writer.toBits, al.2, List.length_append, length_byteBits, length_natBits]; rfl
  have hsize : (pushBe32 w'.align.out (adler32 data)).size = w'.align.out.size + 4 := by
    simp [pushBe32, ByteArray.size_push]
  rw [hn, List.length_append, List.length_append, length_natBits, h16] at hlen
  simp only [blockTokens, Nat.sub_zero] at hb
  omega

/-- 固定ハフマンで圧縮したものを展開すると、元のデータに戻る -/
theorem decompress_compressFixed (data : ByteArray) (limit : Nat) (hl : data.size ≤ limit) :
    decompress (compressFixed data) limit = .ok data := by
  have := emits_fixed limit true .empty (tokenize data) (valid_tokenize data)
    (by rw [foldl_tokenize]; exact hl)
    { out := ByteArray.empty.push 0x78 |>.push 0x9c } (Nat.two_pow_pos 0) (by decide)
  rw [foldl_tokenize] at this
  exact zlib_roundtrip data limit _ this

end Hlang.Zlib
