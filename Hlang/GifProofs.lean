import Hlang.Gif
import Hlang.ZlibProofs

/-!
`Hlang.Gif` の LZW の証明。

* `lzwDecode_lzwEncode`: 画素の列を圧縮して展開すると、元に戻る
* `lzwDecode_size`: どんな入力でも、成功したら指定した画素数以上になる
-/

namespace Hlang.Gif

open Hlang.Zlib (natBits byteBits dataBits put_spec align_spec)

/-! ## ビットの読み出し -/

theorem readBitsAt_spec (data : ByteArray) (n v pos : Nat) (rest : List Bool) (hv : v < 2 ^ n)
    (h : natBits v n ++ rest <+: (dataBits data).drop pos) : readBitsAt data pos n = v := by
  induction n generalizing v pos with
  | zero =>
    have : v = 0 := Nat.lt_one_iff.mp hv
    subst this; rfl
  | succ n ih =>
    rw [Hlang.Zlib.natBits_succ, List.cons_append] at h
    obtain ⟨hb, h'⟩ := Hlang.Zlib.bit_spec (s := ⟨data, pos⟩) h
    have hbit : (data[pos / 8]!.toNat >>> (pos % 8)) &&& 1 = (v.testBit 0).toNat := by
      unfold Hlang.Zlib.bit at hb
      split at hb
      · injection hb with hb; exact congrArg Prod.fst hb
      · cases hb
    have hrest := ih (v / 2) (pos + 1) (by rw [Nat.pow_succ] at hv; omega) h'
    have h0 : (v.testBit 0).toNat = v % 2 := by rw [Nat.toNat_testBit]; simp
    rw [readBitsAt, hbit, hrest, h0]
    omega

theorem readCode_spec (data : ByteArray) (width v pos : Nat) (hv : v < 2 ^ width)
    (hw : 0 < width) (h : natBits v width <+: (dataBits data).drop pos) :
    readCode data pos width = some v ∧ pos + width ≤ data.size * 8 := by
  have hlen : pos + width ≤ data.size * 8 := by
    have h1 := h.length_le
    have h2 : (dataBits data).length = 8 * data.size := by
      rw [dataBits, Hlang.Zlib.length_byteBits]
      rfl
    simp only [List.length_drop, Hlang.Zlib.length_natBits, h2] at h1
    omega
  refine ⟨?_, hlen⟩
  unfold readCode
  rw [ite_eq_right (by omega), readBitsAt_spec data width v pos [] hv (by simpa using h)]

/-! ## 語と表 -/

/-- 読む側の表で、符号 `c` が語 `w` を表す -/
inductive Chain (prefix_ : Array Nat) (suffix : Array UInt8) (clear : Nat) : Nat → List UInt8 → Prop
  | lit {c} : c < clear → Chain prefix_ suffix clear c [c.toUInt8]
  | node {c w} : clear ≤ c → prefix_[c]! < c → Chain prefix_ suffix clear prefix_[c]! w →
      Chain prefix_ suffix clear c (w ++ [suffix[c]!])

theorem emitWord_spec {prefix_ suffix clear c w} (h : Chain prefix_ suffix clear c w)
    (count fuel : Nat) (hf : c < fuel) (out : ByteArray) :
    emitWord count prefix_ suffix clear fuel c out = w.foldl (emit count) out := by
  induction h generalizing fuel out with
  | lit hc =>
    cases fuel with
    | zero => omega
    | succ f => simp [emitWord, hc]
  | node h1 h2 _ ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      rw [emitWord, ite_eq_right (by omega), ih f (by omega)]
      simp

theorem foldl_emit (count : Nat) (w : List UInt8) (out : ByteArray)
    (h : out.size + w.length ≤ count) :
    (w.foldl (emit count) out).data.toList = out.data.toList ++ w := by
  induction w generalizing out with
  | nil => simp
  | cons b w ih =>
    simp only [List.length_cons] at h
    have hlt : out.size < count := by omega
    rw [List.foldl_cons, emit, ite_eq_left hlt, ih _ (by simp [ByteArray.size_push]; omega)]
    simp [ByteArray.push]

theorem getElem!_set! {α} [Inhabited α] (a : Array α) (i j : Nat) (v : α) (hi : i < a.size) :
    (a.set! i v)[j]! = if i = j then v else a[j]! := by
  by_cases h : i = j
  · subst h; simp [hi]
  · simp [h, Array.getElem!_eq_getD, Array.getElem?_setIfInBounds_ne h]

/-- `n` 以上の場所を書き換えても、`n` より小さい符号の語は変わらない -/
theorem Chain.set {p s clear c w} (h : Chain p s clear c w) (n o : Nat) (x : UInt8)
    (hp : n < p.size) (hs : n < s.size) (hc : c < n) :
    Chain (p.set! n o) (s.set! n x) clear c w := by
  induction h with
  | lit h => exact .lit h
  | @node c w h1 h2 _ ih =>
    have ep : (p.set! n o)[c]! = p[c]! := by
      rw [getElem!_set! _ _ _ _ hp, ite_eq_right (by omega)]
    have es : (s.set! n x)[c]! = s[c]! := by
      rw [getElem!_set! _ _ _ _ hs, ite_eq_right (by omega)]
    rw [← es]
    exact .node h1 (by rw [ep]; exact h2) (by rw [ep]; exact ih (by omega))

/-! ## 書く側と読む側の不変条件 -/

/-- 書く側。`S` は符号ごとの語 -/
structure EncInv (m : Nat) (e : Enc) (S : Nat → List UInt8) : Prop where
  ok : e.w.Ok
  wn : e.w.n < 8
  wlo : m + 1 ≤ e.width
  whi : e.width ≤ 12
  nlo : 2 ^ m + 2 ≤ e.next
  nw : e.next ≤ 2 ^ e.width
  nhi : e.next < 4096
  cur : e.cur < e.next ∧ e.cur ≠ 2 ^ m ∧ e.cur ≠ 2 ^ m + 1
  lit : ∀ c, c < 2 ^ m → S c = [c.toUInt8]
  ne : S e.cur ≠ []
  table : ∀ key code : Nat, e.table[key]? = some code → ∃ p k, key = p * 256 + k ∧ k < 256 ∧
    p < e.next ∧ 2 ^ m + 2 ≤ code ∧ code < e.next ∧ S p ≠ [] ∧ S code = S p ++ [k.toUInt8]

/-- 読む側の表が、`n` より小さい符号について `S` と合っている -/
structure Tables (m : Nat) (d : Dec) (S : Nat → List UInt8) (n : Nat) : Prop where
  sp : d.prefix_.size = 4096
  ss : d.suffix.size = 4096
  sf : d.first.size = 4096
  lit : ∀ c, c < 2 ^ m → d.first[c]! = c.toUInt8
  word : ∀ c, 2 ^ m + 2 ≤ c → c < n →
    Chain d.prefix_ d.suffix (2 ^ m) c (S c) ∧ d.first[c]! = (S c).headD 0

structure DecInv (m : Nat) (e : Enc) (d : Dec) (S : Nat → List UInt8) (done : List UInt8) :
    Prop where
  width : d.width = e.width
  pos : d.pos = e.w.toBits.length
  out : d.out.data.toList ++ S e.cur = done
  tab : Tables m d S d.avail
  /-- 直前に読んだ符号。表は書く側より 1 つ遅れる -/
  old : (d.old = none ∧ d.avail = 2 ^ m + 2 ∧ e.next = 2 ^ m + 2) ∨
    (∃ o, d.old = some o ∧ e.next = d.avail + 1 ∧ 2 ^ m + 2 ≤ d.avail ∧ o < d.avail ∧
      o ≠ 2 ^ m ∧ o ≠ 2 ^ m + 1 ∧ S o ≠ [] ∧ S d.avail = S o ++ [(S e.cur).headD 0])

theorem chain_of {m d S n} (t : Tables m d S n) (lit : ∀ c, c < 2 ^ m → S c = [c.toUInt8])
    (c : Nat) (hc : c < n) (h1 : c ≠ 2 ^ m) (h2 : c ≠ 2 ^ m + 1) :
    Chain d.prefix_ d.suffix (2 ^ m) c (S c) ∧ d.first[c]! = (S c).headD 0 := by
  by_cases h : c < 2 ^ m
  · rw [lit c h]
    exact ⟨.lit h, t.lit c h⟩
  · exact t.word c (by omega) hc

/-- 書く側の符号 `e.cur` を読んだあとの、読む側 -/
structure After (m : Nat) (e : Enc) (d d' : Dec) (S : Nat → List UInt8) (done : List UInt8) :
    Prop where
  width : d'.width = if e.next + 1 > 2 ^ e.width && e.width < 12 then e.width + 1 else e.width
  pos : d'.pos = d.pos + e.width
  out : d'.out.data.toList = done
  tab : Tables m d' S e.next
  avail : d'.avail = e.next
  old : d'.old = some e.cur

theorem pow_m {m : Nat} (h2 : 2 ≤ m) (h8 : m ≤ 8) : 4 ≤ 2 ^ m ∧ 2 ^ m ≤ 256 :=
  ⟨Nat.pow_le_pow_right (n := 2) (by decide) h2, Nat.pow_le_pow_right (n := 2) (by decide) h8⟩

/-- 語の符号を 1 つ読む -/
theorem read_word (data : ByteArray) (m count f : Nat) (h2 : 2 ≤ m) (h8 : m ≤ 8)
    (e : Enc) (d : Dec) (S) (done : List UInt8)
    (hE : EncInv m e S) (hD : DecInv m e d S done) (hlen : done.length ≤ count)
    (hbits : natBits e.cur e.width <+: (dataBits data).drop d.pos) :
    ∃ d', decLoop data m count (f + 1) d = decLoop data m count f d' ∧ After m e d d' S done := by
  obtain ⟨hw, hpos, hout, htab, hold⟩ := hD
  obtain ⟨p, s, fi, out, width, avail, old, pos⟩ := d
  simp only at hw hpos hout htab hold hbits
  subst width
  have hm := pow_m h2 h8
  have hwlo := hE.wlo
  have hnw := hE.nw
  have hnhi := hE.nhi
  have hcur := hE.cur
  have hrc := (readCode_spec data e.width e.cur pos (by omega) (by omega) hbits).1
  have hsz : out.size + (S e.cur).length = done.length := by
    rw [← hout, List.length_append]; rfl
  have hpos' : 0 < (S e.cur).length := List.length_pos_iff.mpr hE.ne
  have hlt : ¬ count ≤ out.size := by omega
  have hclear : 1 <<< m = 2 ^ m := Nat.one_shiftLeft m
  have hcur4096 : e.cur < 4097 := by omega
  have hfold : ∀ (l : List UInt8), l = S e.cur → (l.foldl (emit count) out).data.toList = done := by
    intro l hl
    subst hl
    rw [foldl_emit count _ out (by omega), hout]
  rw [decLoop]
  simp only [hclear, ite_eq_right hlt, hrc]
  rw [ite_eq_right (by simpa using hcur.2.2), ite_eq_right (by simpa using hcur.2.1)]
  rcases hold with ⟨ho, ha, hn⟩ | ⟨o, ho, hn, ha, hoa, ho1, ho2, hone, hS⟩
  · subst ho
    have hlit : e.cur < 2 ^ m := by omega
    have hg : ¬ (decide (e.cur > avail) || ((none : Option Nat).isNone && decide (e.cur ≥ 2 ^ m))) = true := by
      simp; omega
    rw [ite_eq_right hg]
    obtain ⟨hc, _⟩ := chain_of htab hE.lit e.cur (by first | omega | (simp only; omega)) hcur.2.1 hcur.2.2
    refine ⟨_, rfl, ?_⟩
    have hnow : ¬ (e.next + 1 > 2 ^ e.width) := by
      have : 2 ^ (m + 1) ≤ 2 ^ e.width := Nat.pow_le_pow_right (by omega) hwlo
      rw [Nat.pow_succ] at this; omega
    refine ⟨by simp [hnow], rfl, ?_, ?_, by simp only; omega, rfl⟩
    · simp only
      rw [emitWord_spec hc count 4097 hcur4096]
      exact hfold _ rfl
    · rw [hn, ← ha]; exact ⟨htab.sp, htab.ss, htab.sf, htab.lit, htab.word⟩
  · subst ho
    have hg : ¬ (decide (e.cur > avail) || ((some o).isNone && decide (e.cur ≥ 2 ^ m))) = true := by
      simp; omega
    rw [ite_eq_right hg]
    have hav : avail < 4096 := by omega
    simp only [ite_eq_left hav]
    have hsp : p.size = 4096 := htab.sp
    have hss : s.size = 4096 := htab.ss
    have hsf : fi.size = 4096 := htab.sf
    obtain ⟨hco, hfo⟩ := chain_of htab hE.lit o hoa ho1 ho2
    simp only at hco hfo
    -- 足す語の末尾は、いま読んだ語の先頭
    have hlast : (if (e.cur == avail) = true then fi[o]! else fi[e.cur]!) = (S e.cur).headD 0 := by
      by_cases h : e.cur = avail
      · simp only [h, beq_self_eq_true, ite_true]
        rw [hfo, hS]
        cases hx : S o with
        | nil => exact absurd hx hone
        | cons => rfl
      · rw [ite_eq_right (by simpa using h)]
        exact (chain_of htab hE.lit e.cur (by first | omega | (simp only; omega)) hcur.2.1 hcur.2.2).2
    rw [hlast]
    have htab' : Tables m
        ⟨p.set! avail o, s.set! avail ((S e.cur).headD 0), fi.set! avail fi[o]!, out, e.width,
          avail, some o, pos⟩ S e.next := by
      refine ⟨by simp [hsp], by simp [hss], by simp [hsf], ?_, ?_⟩
      · intro c hc
        simp only
        rw [getElem!_set! _ _ _ _ (by omega), ite_eq_right (by omega)]
        exact htab.lit c hc
      · intro c hc1 hc2
        simp only
        rw [getElem!_set! fi _ _ _ (by omega)]
        by_cases hc : avail = c
        · subst hc
          have ep : (p.set! avail o)[avail]! = o := by
            rw [getElem!_set! _ _ _ _ (by omega), ite_eq_left rfl]
          have es : (s.set! avail ((S e.cur).headD 0))[avail]! = (S e.cur).headD 0 := by
            rw [getElem!_set! _ _ _ _ (by omega), ite_eq_left rfl]
          constructor
          · rw [hS]
            conv => arg 5; arg 2; rw [← es]
            exact .node (by omega) (by rw [ep]; exact hoa)
              (by rw [ep]; exact hco.set avail o _ (by omega) (by omega) hoa)
          · rw [ite_eq_left rfl, hfo, hS]
            cases hx : S o with
            | nil => exact absurd hx hone
            | cons => rfl
        · obtain ⟨h1, h2'⟩ := htab.word c hc1 (by first | omega | (simp only; omega))
          rw [ite_eq_right hc]
          have q1 : avail < p.size := by rw [hsp]; exact hav
          have q2 : avail < s.size := by rw [hss]; exact hav
          have q3 : c < avail := by
            have : c < e.next := hc2
            omega
          exact ⟨h1.set avail o _ q1 q2 q3, h2'⟩
    obtain ⟨hc, _⟩ := chain_of htab' hE.lit e.cur hcur.1 hcur.2.1 hcur.2.2
    simp only at hc
    refine ⟨_, rfl, ?_⟩
    have hcond : (avail + 1 == 1 <<< e.width && decide (e.width < 12))
        = (decide (e.next + 1 > 2 ^ e.width) && decide (e.width < 12)) := by
      rw [Nat.one_shiftLeft, ← hn]
      congr 1
      rw [Bool.eq_iff_iff]; simp; omega
    refine ⟨by simp only [hcond], rfl, ?_, ?_, by simp only; omega, rfl⟩
    · simp only
      rw [emitWord_spec hc count 4097 hcur4096]
      exact hfold _ rfl
    · exact ⟨htab'.sp, htab'.ss, htab'.sf, htab'.lit, htab'.word⟩

/-- クリア符号を読む -/
theorem read_clear (data : ByteArray) (m count f : Nat) (h2 : 2 ≤ m) (h8 : m ≤ 8)
    (d : Dec) (hlt : d.out.size < count) (hw : m + 1 ≤ d.width)
    (hbits : natBits (2 ^ m) d.width <+: (dataBits data).drop d.pos) :
    decLoop data m count (f + 1) d = decLoop data m count f
      { d with pos := d.pos + d.width, width := m + 1, avail := 2 ^ m + 2, old := none } := by
  have hm := pow_m h2 h8
  have hlt2 : 2 ^ m < 2 ^ d.width := Nat.pow_lt_pow_right (by omega) (by omega)
  have hrc := (readCode_spec data d.width (2 ^ m) d.pos hlt2 (by omega) hbits).1
  obtain ⟨p, s, fi, out, width, avail, old, pos⟩ := d
  simp only at hrc hlt ⊢
  rw [decLoop]
  simp only [Nat.one_shiftLeft, ite_eq_right (Nat.not_le.mpr hlt), hrc]
  rw [ite_eq_right (by simp), ite_eq_left (by simp)]

/-! ## 書く側の 1 手 -/

def fin (e : Enc) : Zlib.Writer := e.w.put e.cur e.width

theorem put_prefix (w : Zlib.Writer) (v len : Nat) (hw : w.Ok) (hv : v < 2 ^ len) :
    w.toBits <+: (w.put v len).toBits := by
  rw [(put_spec w v len hw hv).1]; exact List.prefix_append _ _

theorem put_length (w : Zlib.Writer) (v len : Nat) (hw : w.Ok) (hv : v < 2 ^ len) :
    (w.put v len).toBits.length = w.toBits.length + len := by
  rw [(put_spec w v len hw hv).1]; simp

def upd (S : Nat → List UInt8) (n : Nat) (w : List UInt8) : Nat → List UInt8 :=
  fun c => if c = n then w else S c

/-- 1 画素を読み込んだときの 3 つの場合。どれでも不変条件が保たれる -/
theorem step_cases (m : Nat) (h2 : 2 ≤ m) (h8 : m ≤ 8) (e : Enc) (S) (hE : EncInv m e S)
    (k : UInt8) (hk : k.toNat < 2 ^ m) :
    (∃ code, encStep m e k.toNat = { e with cur := code } ∧ EncInv m { e with cur := code } S ∧
      S code = S e.cur ++ [k]) ∨
    (∃ S' e' width', encStep m e k.toNat = e' ∧ EncInv m e' S' ∧ e'.cur = k.toNat ∧
      width' = (if e.next + 1 > 2 ^ e.width && e.width < 12 then e.width + 1 else e.width) ∧
      (fin e).Ok ∧
      ((e'.w = fin e ∧ e'.next = e.next + 1 ∧ e'.width = width' ∧
          S' = upd S e.next (S e.cur ++ [k])) ∨
       (e'.w = (fin e).put (2 ^ m) width' ∧ e'.next = 2 ^ m + 2 ∧ e'.width = m + 1 ∧
          m + 1 ≤ width' ∧ 2 ^ m < 2 ^ width'))) := by
  have hm := pow_m h2 h8
  have hcur := hE.cur
  have hnw := hE.nw
  have hnhi := hE.nhi
  have hwlo := hE.wlo
  have hwhi := hE.whi
  have hnlo := hE.nlo
  have hk256 : k.toNat < 256 := k.toNat_lt
  obtain ⟨w, table, next, width, cur⟩ := e
  simp only [fin] at *
  cases hl : table[cur * 256 + k.toNat]? with
  | some code =>
    left
    obtain ⟨p, k', hkey, hk', _, hc1, hc2, hne, hS⟩ := hE.table _ _ hl
    simp only at hc2
    have hp : p = cur := by omega
    have hk2 : k' = k.toNat := by omega
    subst hp; subst hk2
    have hS' : S code = S p ++ [k] := by simpa using hS
    refine ⟨code, by simp [encStep, hl], ?_, hS'⟩
    exact ⟨hE.ok, hE.wn, hwlo, hwhi, hnlo, hnw, hnhi,
      ⟨hc2, by simp only; omega, by simp only; omega⟩, hE.lit, by simp [hS'], hE.table⟩
  | none =>
    right
    have hcw : cur < 2 ^ width := by omega
    obtain ⟨_, pok, pn⟩ := put_spec w cur width hE.ok hcw
    have pn8 : (w.put cur width).n < 8 := by omega
    have hklit : S k.toNat = [k] := by rw [hE.lit _ hk]; simp
    let width' := if next + 1 > 2 ^ width && width < 12 then width + 1 else width
    have hwd : width ≤ width' ∧ width' ≤ 12 ∧ (next + 1 < 4096 → next + 1 ≤ 2 ^ width') := by
      simp only [width']
      split
      · rename_i h
        simp at h
        refine ⟨by omega, by omega, fun _ => ?_⟩
        rw [Nat.pow_succ]; omega
      · rename_i h
        simp at h
        refine ⟨by omega, by omega, fun hlt => ?_⟩
        by_cases hx : 2 ^ width < next + 1
        · have h12 : 12 ≤ width := h hx
          have : width = 12 := by omega
          subst this
          omega
        · omega
    have hstep : encStep m ⟨w, table, next, width, cur⟩ k.toNat
        = if next + 1 == 4096 then ⟨(w.put cur width).put (2 ^ m) width', {}, 2 ^ m + 2, m + 1, k.toNat⟩
          else ⟨w.put cur width, table.insert (cur * 256 + k.toNat) next, next + 1, width', k.toNat⟩ := by
      simp only [encStep, hl, Nat.one_shiftLeft, width']
    have h2w : 2 ^ m + 4 ≤ 2 ^ (m + 1) := by rw [Nat.pow_succ]; omega
    by_cases hr : next + 1 = 4096
    · have hcl : 2 ^ m < 2 ^ width' := Nat.pow_lt_pow_right (by omega) (by omega)
      obtain ⟨_, qok, qn⟩ := put_spec (w.put cur width) (2 ^ m) width' pok hcl
      refine ⟨S, _, width', hstep.trans (ite_eq_left (by simpa using hr)), ?_, rfl, rfl, pok,
        .inr ⟨rfl, rfl, rfl, by omega, hcl⟩⟩
      refine ⟨qok, by simp only; omega, Nat.le_refl _, by simp only; omega, Nat.le_refl _,
        by simp only; omega, by simp only; omega, ⟨by simp only; omega, by simp only; omega,
        by simp only; omega⟩, hE.lit, by simp [hklit], ?_⟩
      intro key code h
      simp at h
    · refine ⟨upd S next (S cur ++ [k]), _, width', hstep.trans (ite_eq_right (by simpa using hr)),
        ?_, rfl, rfl, pok, .inl ⟨rfl, rfl, rfl, rfl⟩⟩
      have hkn : k.toNat ≠ next := by omega
      have hcn : cur ≠ next := by omega
      refine ⟨pok, pn8, by simp only; omega, hwd.2.1, by simp only; omega,
        hwd.2.2 (by omega), by simp only; omega,
        ⟨by simp only; omega, by simp only; omega, by simp only; omega⟩, ?_, ?_, ?_⟩
      · intro c hc
        rw [upd, ite_eq_right (by omega)]; exact hE.lit c hc
      · simp [upd, hkn, hklit]
      · intro key code h
        simp only at h ⊢
        rw [Std.HashMap.getElem?_insert] at h
        split at h
        · rename_i heq
          injection h with h
          subst h
          have heq : cur * 256 + k.toNat = key := by simpa using heq
          refine ⟨cur, k.toNat, heq.symm, hk256, by omega, hnlo, by omega, ?_, ?_⟩
          · simp [upd, hcn]; exact hE.ne
          · simp [upd, hcn]
        · obtain ⟨p, k', hkey, hk', hpn, hc1, hc2, hne, hS⟩ := hE.table _ _ h
          simp only at hc2 hpn
          have hcode : code ≠ next := by omega
          have hp : p ≠ next := by omega
          refine ⟨p, k', hkey, hk', by omega, hc1, by omega, ?_, ?_⟩
          · simp [upd, hp]; exact hne
          · simp [upd, hp, hcode, hS]

/-! ## 画素の列全体 -/

def steps (m : Nat) (e : Enc) (l : List UInt8) : Enc := l.foldl (fun e b => encStep m e b.toNat) e

theorem clear_lt {m w : Nat} (h : m + 1 ≤ w) : 2 ^ m < 2 ^ w :=
  Nat.pow_lt_pow_right (by omega) (by omega)

theorem fin_spec {m e S} (hE : EncInv m e S) :
    (fin e).Ok ∧ (fin e).n < 8 ∧ e.w.toBits <+: (fin e).toBits ∧
    (fin e).toBits = e.w.toBits ++ natBits e.cur e.width := by
  have hcw : e.cur < 2 ^ e.width := Nat.lt_of_lt_of_le hE.cur.1 hE.nw
  obtain ⟨h1, h2, h3⟩ := put_spec e.w e.cur e.width hE.ok hcw
  exact ⟨h2, by simp only [fin]; omega, put_prefix _ _ _ hE.ok hcw, h1⟩

/-- 書いたビット列は、後から伸びるだけ -/
theorem steps_spec (m : Nat) (h2 : 2 ≤ m) (h8 : m ≤ 8) (l : List UInt8)
    (hl : ∀ b ∈ l, b.toNat < 2 ^ m) (e : Enc) (S) (hE : EncInv m e S) :
    ∃ S', EncInv m (steps m e l) S' ∧ e.w.toBits <+: (fin (steps m e l)).toBits := by
  induction l generalizing e S with
  | nil => exact ⟨S, hE, (fin_spec hE).2.2.1⟩
  | cons k l ih =>
    have hl' : ∀ b ∈ l, b.toNat < 2 ^ m := fun b hb => hl b (by simp [hb])
    have hs : steps m e (k :: l) = steps m (encStep m e k.toNat) l := rfl
    rcases step_cases m h2 h8 e S hE k (hl k (by simp)) with
      ⟨code, he, hE', _⟩ | ⟨S', e', width', he, hE', _, _, hok, hc⟩
    · rw [hs, he]; exact ih hl' _ _ hE'
    · obtain ⟨S'', h1, h3⟩ := ih hl' _ _ hE'
      rw [hs, he]
      refine ⟨S'', h1, (fin_spec hE).2.2.1.trans (List.IsPrefix.trans ?_ h3)⟩
      rcases hc with ⟨hw, _⟩ | ⟨hw, _, _, _, hcl⟩
      · rw [hw]; exact List.prefix_rfl
      · rw [hw]; exact put_prefix _ _ _ hok hcl

theorem prefix_drop {α} {a b c : List α} (h : a ++ b <+: c) : b <+: c.drop a.length := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨t, by simp⟩

/-- 続きの画素 `rest` を書いた列を読むと、`done ++ rest` になる -/
theorem loop_spec (data : ByteArray) (m count : Nat) (h2 : 2 ≤ m) (h8 : m ≤ 8)
    (rest : List UInt8) (hr : ∀ b ∈ rest, b.toNat < 2 ^ m)
    (e : Enc) (d : Dec) (S) (done : List UInt8) (fuel : Nat)
    (hE : EncInv m e S) (hD : DecInv m e d S done) (hc : count = done.length + rest.length)
    (hf : data.size * 8 + 1 ≤ fuel + d.pos)
    (hbits : (fin (steps m e rest)).toBits <+: dataBits data) :
    ∃ out, decLoop data m count fuel d = .ok out ∧ out.data.toList = done ++ rest := by
  have hm := pow_m h2 h8
  induction rest generalizing e d S done fuel with
  | nil =>
    have hb : (fin e).toBits <+: dataBits data := hbits
    rw [(fin_spec hE).2.2.2] at hb
    have hb := prefix_drop hb
    rw [← hD.pos] at hb
    have hcw : e.cur < 2 ^ e.width := Nat.lt_of_lt_of_le hE.cur.1 hE.nw
    have hwlo := hE.wlo
    have hin := (readCode_spec data e.width e.cur d.pos hcw (by omega) hb).2
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    obtain ⟨d', hd, ha⟩ := read_word data m count f h2 h8 e d S done hE hD (by simp [hc]) hb
    refine ⟨d'.out, ?_, by simpa using ha.out⟩
    rw [hd]
    have hsz : count ≤ d'.out.size := by
      have : d'.out.size = done.length := by rw [← ha.out]; rfl
      simp at hc; omega
    cases f with
    | zero => rfl
    | succ f =>
      obtain ⟨p, s, fi, out, width, avail, old, pos⟩ := d'
      rw [decLoop]
      exact ite_eq_left hsz
  | cons k l ih =>
    have hk : k.toNat < 2 ^ m := hr k (by simp)
    have hl : ∀ b ∈ l, b.toNat < 2 ^ m := fun b hb => hr b (by simp [hb])
    have hs : steps m e (k :: l) = steps m (encStep m e k.toNat) l := rfl
    have happ : done ++ k :: l = (done ++ [k]) ++ l := by simp
    have hc' : count = (done ++ [k]).length + l.length := by simp at hc ⊢; omega
    rw [happ]
    rcases step_cases m h2 h8 e S hE k hk with
      ⟨code, he, hE', hS⟩ | ⟨S', e', width', he, hE', hcur', hw', hok, hcase⟩
    · -- 辞書にある: 何も書かない
      rw [hs, he] at hbits
      refine ih hl _ d S _ fuel hE' ?_ hc' hf hbits
      refine ⟨hD.width, hD.pos, ?_, hD.tab, ?_⟩
      · show d.out.data.toList ++ S code = done ++ [k]
        rw [hS, ← List.append_assoc, hD.out]
      · have hh : (S code).headD 0 = (S e.cur).headD 0 := by
          rw [hS]
          cases hx : S e.cur with
          | nil => exact absurd hx hE.ne
          | cons => rfl
        rcases hD.old with h | ⟨o, h1, h3, h4, h5, h6, h7, h9, h10⟩
        · exact .inl h
        · exact .inr ⟨o, h1, h3, h4, h5, h6, h7, h9, by show _ = _ ++ [(S code).headD 0]; rw [hh]; exact h10⟩
    · rw [hs, he] at hbits
      obtain ⟨_, _, hmono⟩ := steps_spec m h2 h8 l hl e' S' hE'
      have hew : e'.w.toBits <+: dataBits data := hmono.trans hbits
      have hfin : (fin e).toBits <+: e'.w.toBits := by
        rcases hcase with ⟨hw, _⟩ | ⟨hw, _, _, _, hcl⟩
        · rw [hw]; exact List.prefix_rfl
        · rw [hw]; exact put_prefix _ _ _ hok hcl
      have hb : (fin e).toBits <+: dataBits data := hfin.trans hew
      rw [(fin_spec hE).2.2.2] at hb
      have hb := prefix_drop hb
      rw [← hD.pos] at hb
      have hcw : e.cur < 2 ^ e.width := Nat.lt_of_lt_of_le hE.cur.1 hE.nw
      have hwlo := hE.wlo
      have hin := (readCode_spec data e.width e.cur d.pos hcw (by omega) hb).2
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      obtain ⟨d', hd, ha⟩ := read_word data m count f h2 h8 e d S done hE hD
        (by simp at hc; omega) hb
      rw [hd]
      have hpos' : d'.pos = (fin e).toBits.length := by
        rw [(fin_spec hE).2.2.2, ha.pos, hD.pos]; simp
      have hklit : S k.toNat = [k] := by rw [hE.lit _ hk]; simp
      rcases hcase with ⟨hw, hn, hwd, hS'⟩ | ⟨hw, hn, hwd, hwlo', hcl⟩
      · -- 語を 1 つ増やす
        refine ih hl e' d' S' _ f hE' ?_ hc' (by rw [ha.pos]; omega) hbits
        have hcn : e.cur ≠ e.next := by have := hE.cur.1; omega
        have hkn : k.toNat ≠ e.next := by have := hE.nlo; omega
        have hSk : S' e'.cur = [k] := by rw [hcur', hS', upd, ite_eq_right hkn, hklit]
        refine ⟨by rw [ha.width, hwd, hw'], by rw [hpos', hw], by rw [ha.out, hSk], ?_, ?_⟩
        · rw [ha.avail]
          refine ⟨ha.tab.sp, ha.tab.ss, ha.tab.sf, ha.tab.lit, fun c c1 c2 => ?_⟩
          rw [hS', upd, ite_eq_right (by omega)]
          exact ha.tab.word c c1 c2
        · right
          refine ⟨e.cur, ha.old, by rw [hn, ha.avail], by rw [ha.avail]; exact hE.nlo,
            by rw [ha.avail]; exact hE.cur.1, hE.cur.2.1, hE.cur.2.2, ?_, ?_⟩
          · rw [hS', upd, ite_eq_right hcn]; exact hE.ne
          · rw [hSk, ha.avail, hS', upd, upd, ite_eq_left rfl, ite_eq_right hcn]
            rfl
      · -- 表がいっぱい: クリア符号も読む
        have hcb : (fin e).toBits ++ natBits (2 ^ m) width' <+: dataBits data := by
          rw [← (put_spec _ _ _ hok hcl).1, ← hw]; exact hew
        have hcb := prefix_drop hcb
        rw [← hpos', hw', ← ha.width] at hcb
        have hdw : m + 1 ≤ d'.width := by rw [ha.width, ← hw']; exact hwlo'
        have hin2 := (readCode_spec data d'.width (2 ^ m) d'.pos (clear_lt hdw) (by omega) hcb).2
        have hpe : d'.pos = d.pos + e.width := ha.pos
        obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
        have hdlt : d'.out.size < count := by
          have : d'.out.size = done.length := by rw [← ha.out]; rfl
          simp at hc; omega
        rw [read_clear data m count g h2 h8 d' hdlt hdw hcb]
        refine ih hl e' _ S' _ g hE' ?_ hc' (by show _ ≤ g + (d'.pos + d'.width); omega) hbits
        have hSk : S' e'.cur = [k] := by
          rw [hcur', hE'.lit _ hk]; simp
        refine ⟨by rw [hwd], ?_, by show d'.out.data.toList ++ _ = _; rw [ha.out, hSk], ?_, ?_⟩
        · show d'.pos + d'.width = e'.w.toBits.length
          rw [hw, put_length _ _ _ hok hcl, hpos', ha.width, hw']
        · exact ⟨ha.tab.sp, ha.tab.ss, ha.tab.sf, ha.tab.lit,
            fun c c1 c2 => absurd c2 (by show ¬ c < 2 ^ m + 2; omega)⟩
        · exact .inl ⟨rfl, rfl, hn⟩

/-! ## 往復 -/

theorem encLoop_eq (pixels : ByteArray) (m i : Nat) (e : Enc) :
    encLoop pixels m i e = steps m e (pixels.data.toList.drop i) := by
  induction h : pixels.size - i generalizing i e with
  | zero =>
    rw [encLoop, dite_eq_right (by omega), List.drop_eq_nil_of_le (by
      show pixels.size ≤ i; omega)]
    rfl
  | succ n ih =>
    have hi : i < pixels.size := by omega
    have hil : i < pixels.data.toList.length := hi
    rw [encLoop, dite_eq_left hi, ih (i + 1) _ (by omega), List.drop_eq_getElem_cons hil]
    rfl

theorem lzwDecode_lzwEncode (pixels : ByteArray) (m : Nat) (h2 : 2 ≤ m) (h8 : m ≤ 8)
    (hne : 0 < pixels.size) (hv : ∀ b ∈ pixels.data.toList, b.toNat < 2 ^ m) :
    lzwDecode (lzwEncode pixels m) m pixels.size = .ok pixels := by
  have hm := pow_m h2 h8
  have hl0 : 0 < pixels.data.toList.length := hne
  obtain ⟨k, l, hkl⟩ := List.exists_cons_of_length_pos hl0
  have hk : k.toNat < 2 ^ m := hv k (by rw [hkl]; simp)
  have hl : ∀ b ∈ l, b.toNat < 2 ^ m := fun b hb => hv b (by rw [hkl]; simp [hb])
  have hfirst : pixels[0]! = k := by
    rw [getElem!_pos pixels 0 hne]
    show pixels.data[0] = k
    have : pixels.data.toList[0]? = some k := by rw [hkl]; rfl
    rw [Array.getElem?_toList] at this
    exact (Array.getElem?_eq_some_iff.mp this).2
  have h0 : ({ out := .empty } : Zlib.Writer).Ok := by simp [Zlib.Writer.Ok]
  have hcl : 2 ^ m < 2 ^ (m + 1) := clear_lt (Nat.le_refl _)
  obtain ⟨w1, w2, w3⟩ := put_spec { out := .empty } (2 ^ m) (m + 1) h0 hcl
  have hw0 : (Zlib.Writer.put { out := .empty } (2 ^ m) (m + 1)).toBits = natBits (2 ^ m) (m + 1) := by
    rw [w1]; rfl
  have hinit : encInit m k.toNat =
      ⟨Zlib.Writer.put { out := .empty } (2 ^ m) (m + 1), {}, 2 ^ m + 2, m + 1, k.toNat⟩ := by
    simp only [encInit, Nat.one_shiftLeft]
  have hE : EncInv m (encInit m k.toNat) (fun c => [c.toUInt8]) := by
    rw [hinit]
    have h4 : 2 ^ m + 2 ≤ 2 ^ (m + 1) := by rw [Nat.pow_succ]; omega
    refine ⟨w2, by show (Zlib.Writer.put _ _ _).n < 8; omega, Nat.le_refl _,
      by show m + 1 ≤ 12; omega, Nat.le_refl _, h4, by show 2 ^ m + 2 < 4096; omega,
      ⟨by show k.toNat < 2 ^ m + 2; omega, by show k.toNat ≠ 2 ^ m; omega,
        by show k.toNat ≠ 2 ^ m + 1; omega⟩, fun _ _ => rfl, by simp, ?_⟩
    intro key code h
    simp at h
  -- 出力のビット列
  let e := steps m (encInit m k.toNat) l
  have henc : lzwEncode pixels m = encFinish m e := by
    rw [lzwEncode, encLoop_eq, hfirst, hkl]
    rfl
  obtain ⟨S', hE', hmono⟩ := steps_spec m h2 h8 l hl _ _ hE
  obtain ⟨f1, f2, _, _⟩ := fin_spec hE'
  have hdata : (fin e).toBits <+: dataBits (lzwEncode pixels m) := by
    rw [henc]
    let width := if e.next == 1 <<< e.width && e.width < 12 then e.width + 1 else e.width
    have hwd : m + 1 ≤ width := by
      have : m + 1 ≤ e.width := hE'.wlo
      simp only [width]; split <;> omega
    have heoi : 2 ^ m + 1 < 2 ^ width := by
      have : 2 ^ (m + 1) ≤ 2 ^ width := Nat.pow_le_pow_right (by omega) hwd
      rw [Nat.pow_succ] at this; omega
    have hf : encFinish m e = ((fin e).put (2 ^ m + 1) width).align.out := by
      simp only [encFinish, fin, width, Nat.one_shiftLeft]
    rw [hf]
    obtain ⟨_, q2, q3⟩ := put_spec (fin e) (2 ^ m + 1) width f1 heoi
    exact (put_prefix _ _ _ f1 heoi).trans (align_spec _ q2 (by rw [q3]; exact Nat.mod_lt _ (by decide)))
  -- 読む側: 最初にクリア符号を読む
  have hc0 : natBits (2 ^ m) (m + 1) <+: (dataBits (lzwEncode pixels m)).drop 0 := by
    rw [List.drop_zero, ← hw0]
    have := hmono.trans hdata
    rw [hinit] at this
    exact this
  have hin := (readCode_spec _ (m + 1) (2 ^ m) 0 hcl (by omega) hc0).2
  have hclr := read_clear (lzwEncode pixels m) m pixels.size ((lzwEncode pixels m).size * 8) h2 h8
    (decInit m pixels.size) (by show 0 < pixels.size; exact hne) (Nat.le_refl _) hc0
  have htab : Tables m { decInit m pixels.size with
      pos := 0 + (m + 1), width := m + 1, avail := 2 ^ m + 2, old := none }
      (fun c => [c.toUInt8]) (2 ^ m + 2) := by
    refine ⟨by simp [decInit], by simp [decInit], by simp [decInit], ?_,
      fun c c1 c2 => absurd c2 (by omega)⟩
    intro c hc
    have : c < 4096 := by omega
    simp [decInit, this]
  have hD : DecInv m (encInit m k.toNat) { decInit m pixels.size with
      pos := 0 + (m + 1), width := m + 1, avail := 2 ^ m + 2, old := none }
      (fun c => [c.toUInt8]) [k] := by
    refine ⟨by rw [hinit], ?_, ?_, htab, .inl ⟨rfl, rfl, by rw [hinit]⟩⟩
    · show 0 + (m + 1) = (encInit m k.toNat).w.toBits.length
      rw [hinit]; show _ = (Zlib.Writer.put _ _ _).toBits.length
      rw [hw0, Hlang.Zlib.length_natBits, Nat.zero_add]
    · rw [hinit]
      show [] ++ [k.toNat.toUInt8] = [k]
      simp
  obtain ⟨out, hout, hlist⟩ := loop_spec (lzwEncode pixels m) m pixels.size h2 h8 l hl _ _ _ [k]
    ((lzwEncode pixels m).size * 8) hE hD
    (by show pixels.data.toList.length = _; rw [hkl]; simp; omega)
    (by show _ ≤ _ + (0 + (m + 1)); omega) hdata
  have hout' : out = pixels := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    rw [hlist, hkl]; rfl
  unfold lzwDecode
  rw [ite_eq_right (by simp; omega), show decInit m pixels.size = decInit m pixels.size from rfl]
  simp only [bind, Except.bind, pure, Except.pure]
  rw [hclr]
  simp only [decInit] at hout ⊢
  rw [hout, hout']
  simp

/-! ## どんな入力でも -/

theorem emit_size (count : Nat) (out : ByteArray) (b : UInt8) (h : out.size ≤ count) :
    (emit count out b).size ≤ count := by
  unfold emit
  split
  · rw [ByteArray.size_push]; omega
  · exact h

theorem emitWord_size (count prefix_ suffix clear fuel c) (out : ByteArray) (h : out.size ≤ count) :
    (emitWord count prefix_ suffix clear fuel c out).size ≤ count := by
  induction fuel generalizing c with
  | zero => exact h
  | succ f ih =>
    rw [emitWord]
    split
    · exact emit_size _ _ _ h
    · exact emit_size _ _ _ (ih _)

theorem decLoop_size (data m count fuel d out) (h : d.out.size ≤ count)
    (hr : decLoop data m count fuel d = .ok out) : out.size ≤ count := by
  induction fuel generalizing d with
  | zero => injection hr with hr; subst hr; exact h
  | succ f ih =>
    obtain ⟨p, s, fi, o, width, avail, old, pos⟩ := d
    simp only at h
    rw [decLoop] at hr
    dsimp only at hr
    repeat' split at hr
    all_goals first
      | (injection hr with hr; subst hr; exact h)
      | (injection hr; done)
      | exact ih _ h hr
      | exact ih _ (emitWord_size _ _ _ _ _ _ _ h) hr

/-- どんなバイト列でも、展開に成功したら、ちょうど指定した画素数になる -/
theorem lzwDecode_size (data : ByteArray) (m count : Nat) (out : ByteArray)
    (h : lzwDecode data m count = .ok out) : out.size = count := by
  unfold lzwDecode at h
  split at h
  · cases h
  · simp only [bind, Except.bind, pure, Except.pure] at h
    cases hl : decLoop data m count (data.size * 8 + 1) (decInit m count) with
    | error => simp [hl] at h
    | ok o =>
      have h0 : (decInit m count).out.size ≤ count := Nat.zero_le _
      have hs := decLoop_size _ _ _ _ _ _ h0 hl
      simp only [hl] at h
      split at h
      · cases h
      · injection h with h; subst h; omega

end Hlang.Gif
