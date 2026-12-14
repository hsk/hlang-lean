import Hlang.DeflateSpec
import Hlang.PngProofs

/-!
`Hlang.Zlib.compress` が、仕様 `Hlang.DeflateSpec.Zlib` を満たすことの証明。

`compress_sound`: どんなデータでも、データと圧縮結果は仕様の関係にある。
-/

namespace Hlang.Png

open Hlang.PngSpec (Be32)

theorem be_spec (v : UInt32) : Be32 v.toNat (be v).data.toList := by
  have e : (be v).data.toList
      = [(v >>> 24).toUInt8, (v >>> 16).toUInt8, (v >>> 8).toUInt8, v.toUInt8] := by
    simp [be, Zlib.pushBe32, ByteArray.data_push, ByteArray.empty, ByteArray.emptyWithCapacity]
    <;> rfl
  have val : v.toNat = (v >>> 24).toUInt8.toNat * 2 ^ 24 + (v >>> 16).toUInt8.toNat * 2 ^ 16
      + (v >>> 8).toUInt8.toNat * 2 ^ 8 + v.toUInt8.toNat := by
    have := v.toNat_lt
    simp only [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    have s24 : (24 : UInt32).toNat % 32 = 24 := rfl
    have s16 : (16 : UInt32).toNat % 32 = 16 := rfl
    have s8 : (8 : UInt32).toNat % 32 = 8 := rfl
    rw [s24, s16, s8]
    omega
  rw [e, val]
  exact .mk _ _ _ _

end Hlang.Png

namespace Hlang.Zlib

open Hlang.DeflateSpec (Num ByteBits Codeword ValidLengths Copy Body ThreeBits Run Lengths Tables
  Blocks Adler)

/-! ## ビット列 -/

theorem num_spec (n v : Nat) (h : v < 2 ^ n) : Num n v (natBits v n) := by
  induction n generalizing v with
  | zero =>
    have : v = 0 := Nat.lt_one_iff.mp h
    subst this; exact .zero
  | succ n ih =>
    rw [natBits_succ]
    have e : v = (v.testBit 0).toNat + 2 * (v / 2) := by
      rw [Nat.toNat_testBit]; omega
    have := Num.succ (v.testBit 0) (ih (v / 2) (by rw [Nat.pow_succ] at h; omega))
    rwa [← e] at this

theorem byteBits_spec (l : List UInt8) : ByteBits l (byteBits l) := by
  induction l with
  | nil => exact .nil
  | cons b l ih =>
    have e : byteBits (b :: l) = natBits b.toNat 8 ++ byteBits l := rfl
    rw [e]
    exact .cons (num_spec 8 _ b.toNat_lt) ih

/-! ## 正準ハフマン符号 -/

theorem rfcFirst_eq (l : List Nat) (n : Nat) : rfcFirst l n = DeflateSpec.firstCode l n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rfcFirst, DeflateSpec.firstCode, ih]

theorem rfc_valid {lengths : Array Nat} (h : rfcOk lengths = true) :
    ValidLengths lengths.toList := by
  unfold rfcOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, _⟩ := h
  refine ⟨fun l hl => of_decide_eq_true (List.all_eq_true.mp h1 l hl), fun n hn hn' => ?_⟩
  have := of_decide_eq_true (List.all_eq_true.mp h2 n (by rw [List.mem_range'_1]; omega))
  rwa [rfcFirst_eq] at this

theorem rfc_codeword {lengths : Array Nat} (h : rfcOk lengths = true) {s : Nat}
    (hs : symOk lengths s = true) : Codeword lengths.toList s (codeword lengths s) := by
  obtain ⟨hlt, hpos⟩ := symOk_spec hs
  have valid := rfc_valid h
  unfold rfcOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨_, h3⟩ := h
  have hc := List.all_eq_true.mp h3 s (List.mem_range.mpr hlt)
  rw [Bool.or_eq_true] at hc
  rcases hc with hc | hc
  · have : lengths[s]! = 0 := by simpa using hc
    omega
  have hc := of_decide_eq_true hc
  have hl : s < lengths.toList.length := by simpa using hlt
  have hget : lengths.toList[s] = lengths[s]! := by
    rw [getElem!_pos lengths s hlt, Array.getElem_toList]
  have h15 : lengths[s]! ≤ 15 := valid.1 _ (hget ▸ List.getElem_mem hl)
  have rank : (lengths.toList.take s).count lengths[s]! < lengths.toList.count lengths[s]! := by
    conv => rhs; rw [← List.take_append_drop s lengths.toList, List.drop_eq_getElem_cons hl]
    rw [List.count_append, hget, List.count_cons_self]
    omega
  have fits := valid.2 _ hpos h15
  unfold codeword
  rw [hc, rfcFirst_eq]
  exact .mk (by rw [List.getElem?_eq_getElem hl, hget]) hpos h15 (num_spec _ _ (by omega))

/-! ## ブロックの中身 -/

theorem lenCodes_spec : ∀ i < 29, DeflateSpec.lenCodes[i]? = some (lenBase[i]!, lenExtra[i]!) := by
  decide

theorem distCodes_spec : ∀ i < 30, DeflateSpec.distCodes[i]? = some (distBase[i]!, distExtra[i]!) := by
  decide

/-- 仕様の出力は、直近が先頭 -/
def rev (b : ByteArray) : List UInt8 := b.data.toList.reverse

theorem rev_push (b : ByteArray) (x : UInt8) : rev (b.push x) = x :: rev b := by
  simp [rev, ByteArray.data_push]

theorem copy_spec (back len : Nat) (out : ByteArray) (h0 : 0 < back) (hb : back ≤ out.size) :
    Copy len back (rev out) (rev (copyBack out back len)) := by
  induction len generalizing out with
  | zero => exact .zero
  | succ len ih =>
    rw [copyBack]
    refine .succ h0 (b := out[out.size - back]!) ?_
      (rev_push out _ ▸ ih (out.push _) (by rw [ByteArray.size_push]; omega))
    have hi : out.size - back < out.size := by omega
    have hsz : out.data.toList.length = out.size := by simp
    rw [rev, List.getElem?_reverse (by omega), hsz, getElem!_pos out _ hi,
      show out.size - 1 - (back - 1) = out.size - back by omega,
      List.getElem?_eq_getElem (by omega)]
    rfl

theorem body_spec {litLen distLen : Array Nat} (hl : rfcOk litLen = true)
    (hd : rfcOk distLen = true) (h256 : symOk litLen 256 = true) (ts : List Token)
    (out : ByteArray) (hv : Valid out ts) (hc : ∀ t ∈ ts, tokenCoded litLen distLen t = true) :
    Body litLen.toList distLen.toList (bodyBits litLen distLen ts)
      (rev out) (rev (ts.foldl expandToken out)) := by
  induction ts generalizing out with
  | nil => exact .stop (rfc_codeword hl h256)
  | cons t ts ih =>
    have rest := ih _ hv.2 (fun x hx => hc x (by simp [hx]))
    have ht := hv.1
    have hct := hc t (by simp)
    have e : bodyBits litLen distLen (t :: ts)
        = tokenBits litLen distLen t ++ bodyBits litLen distLen ts := by
      simp [bodyBits, List.append_assoc]
    rw [e, List.foldl_cons]
    unfold TokenOk at ht
    unfold tokenCoded at hct
    unfold tokenBits
    by_cases h0 : t.back = 0
    · rw [ite_eq_left h0] at ht hct ⊢
      have ex : expandToken out t = out.push t.len.toUInt8 := by
        unfold expandToken; rw [ite_eq_left h0]
      rw [ex, rev_push] at rest
      rw [ex]
      exact .literal ht (rfc_codeword hl hct) rest
    · rw [ite_eq_right h0] at ht hct ⊢
      rw [Bool.and_eq_true] at hct
      obtain ⟨l1, l2, l3⟩ := lenCode_ok t.len (by rw [List.mem_range'_1]; omega)
      obtain ⟨d1, d2, d3⟩ := distCode_ok t.back (by rw [List.mem_range'_1]; omega)
      have ex : expandToken out t = copyBack out t.back t.len := by
        unfold expandToken; rw [ite_eq_right h0]
      have cp := copy_spec t.back t.len out (by omega) ht.2.2.2
      have elen : lenBase[codeFor lenBase t.len]! + (t.len - lenBase[codeFor lenBase t.len]!)
          = t.len := by omega
      have edist : distBase[codeFor distBase t.back]! + (t.back - distBase[codeFor distBase t.back]!)
          = t.back := by omega
      rw [ex] at rest ⊢
      refine .copy (s := 257 + codeFor lenBase t.len) (by omega)
        (by rw [Nat.add_sub_cancel_left]; exact lenCodes_spec _ l1)
        (rfc_codeword hl hct.1) (num_spec _ _ l3) (distCodes_spec _ d1) (rfc_codeword hd hct.2)
        (num_spec _ _ d3) (by rw [edist]; simpa [rev] using ht.2.2.2) ?_ rest
      rw [elen, edist]
      exact cp

/-! ## 動的ハフマンの表 -/

theorem threeBits_spec (l : List Nat) (h : ∀ v ∈ l, v < 8) :
    ThreeBits l (l.flatMap fun v => natBits v 3) := by
  induction l with
  | nil => exact .nil
  | cons v l ih =>
    rw [List.flatMap_cons]
    exact .cons (num_spec 3 v (h v (by simp))) (ih fun x hx => h x (by simp [hx]))

theorem lengths_spec {codeLen expected : Array Nat} (hc : rfcOk codeLen = true)
    (h19 : codeLen.size = 19) (runs : List (Nat × Nat × Nat)) (acc : Array Nat)
    (h : runsOk codeLen expected runs acc = true) :
    Lengths codeLen.toList expected.size acc.toList.reverse expected.toList
      (runs.flatMap (runBits codeLen)) := by
  induction runs generalizing acc with
  | nil =>
    have e : acc = expected := by simpa [runsOk] using h
    subst e
    have := Lengths.done (cl := codeLen.toList) (total := acc.size) (acc := acc.toList.reverse)
      (by simp)
    rwa [List.reverse_reverse] at this
  | cons r rest ih =>
    obtain ⟨s, v, n⟩ := r
    rw [runsOk] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨hsize, hsym⟩, hn⟩, hv⟩, hstep⟩ := h
    split at hstep
    · rename_i next hnext
      have tail := ih next hstep
      have hs : s < 19 := by
        have := (symOk_spec hsym).1
        omega
      have run : Run s acc.toList.reverse next.toList.reverse (natBits v n) := by
        unfold stepRun at hnext
        unfold extraBits at hn
        by_cases h16 : s < 16
        · rw [ite_eq_left h16] at hnext hn
          injection hnext with hnext
          subst hn
          subst hnext
          simpa [natBits] using Run.literal (acc := acc.toList.reverse) h16
        · rw [ite_eq_right h16] at hnext hn
          by_cases e16 : s = 16
          · subst e16
            rw [ite_eq_left rfl] at hnext hn
            split at hnext
            · contradiction
            rename_i hne
            injection hnext with hnext
            subst hn
            have hne' : acc.toList ≠ [] := by
              intro e
              exact hne (by rw [← Array.length_toList, e]; rfl)
            have hback : acc.back! = acc.toList.getLast hne' := by
              have hpos : 0 < acc.size := by omega
              rw [List.getLast_eq_getElem]
              simp [Array.back!, getElem!_pos acc (acc.size - 1) (by omega)]
            have erev : acc.toList.reverse = acc.back! :: acc.toList.dropLast.reverse := by
              conv => lhs; rw [← List.dropLast_concat_getLast hne']
              rw [List.reverse_append, hback]
              rfl
            have enext : next.toList.reverse
                = List.replicate (v + 3) acc.back! ++ acc.toList.reverse := by
              rw [← hnext]; simp
            rw [enext, erev]
            exact .previous (num_spec 2 v hv)
          · rw [ite_eq_right e16] at hnext hn
            by_cases e17 : s = 17
            · subst e17
              rw [ite_eq_left rfl] at hnext hn
              injection hnext with hnext
              subst hn
              have enext : next.toList.reverse = List.replicate (v + 3) 0 ++ acc.toList.reverse := by
                rw [← hnext]; simp
              rw [enext]
              exact .zeros (num_spec 3 v hv)
            · rw [ite_eq_right e17] at hnext hn
              injection hnext with hnext
              subst hn
              have e18 : s = 18 := by omega
              subst e18
              have enext : next.toList.reverse = List.replicate (v + 11) 0 ++ acc.toList.reverse := by
                rw [← hnext]; simp
              rw [enext]
              exact .manyZeros (num_spec 7 v hv)
      rw [List.flatMap_cons]
      unfold runBits
      exact .step (by simpa using hsize) (rfc_codeword hc hsym) run tail
    · contradiction

/-- `rfcPlan` が確かめる、符号長の符号長の並び -/
def clLengthsOf (p : Plan) : List Nat :=
  DeflateSpec.clLengths ((List.range' 0 p.ncode).map fun i => p.codeLen[codeOrder[i]!]!)

theorem tables_spec (p : Plan) (ts : Array Token) (h : planOk p ts = true)
    (r : rfcPlan p = true) :
    Tables p.litLen.toList p.distLen.toList (tableBits p) ∧
    rfcOk p.litLen = true ∧ rfcOk p.distLen = true := by
  unfold planOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩,
    hruns⟩ := h
  unfold rfcPlan at r
  simp only [Bool.and_eq_true, beq_iff_eq] at r
  obtain ⟨⟨⟨⟨rc, rl⟩, rd⟩, h19⟩, hcl⟩ := r
  have hcl := of_decide_eq_true hcl
  refine ⟨?_, rl, rd⟩
  have e : clLengthsOf p = p.codeLen.toList := hcl
  have three := threeBits_spec ((List.range' 0 p.ncode).map fun i => p.codeLen[codeOrder[i]!]!)
    (by
      intro v hv
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
      exact of_decide_eq_true (List.all_eq_true.mp h7 i hi))
  rw [List.flatMap_map] at three
  have lens := lengths_spec rc h19 p.runs #[] hruns
  have esize : (p.litLen ++ p.distLen).size
      = p.litLen.size - 257 + 257 + (p.distLen.size - 1) + 1 := by
    simp only [Array.size_append]; omega
  rw [esize, Array.toList_append] at lens
  unfold tableBits
  refine .mk (hlit := p.litLen.size - 257) (hdist := p.distLen.size - 1) (hclen := p.ncode - 4)
    (num_spec 5 _ (by omega)) (num_spec 5 _ (by omega)) (num_spec 4 _ (by omega))
    (by simp; omega) three ?_ ?_ (by simp; omega)
  · change ValidLengths (clLengthsOf p)
    rw [e]; exact rfc_valid rc
  · change Lengths (clLengthsOf p) _ _ _ _
    rw [e]; exact lens

/-! ## ブロックの列 -/

/-- 位置は 8 で割った余りだけが効く -/
theorem blocks_shift {p q : Nat} {l : List Bool} {o o' : List UInt8} (h : Blocks p l o o')
    (e : p % 8 = q % 8) : Blocks q l o o' := by
  have block : ∀ {t p q l o o'}, DeflateSpec.Block t p l o o' → p % 8 = q % 8 → DeflateSpec.Block t q l o o' := by
    intro t p q l o o' h e
    cases h with
    | stored a b c d f g i => exact .stored a (by omega) c d f g i
    | fixed a b c => exact .fixed a b c
    | dynamic a b c d => exact .dynamic a b c d
  induction h generalizing q with
  | final a b c => exact .final a b (block c (by omega))
  | more a b c _ ih => exact .more a b (block c (by omega)) (ih (by omega))

/-- 位置 `pos` に `l` を書くと、出力が `o` から `o'` になる。最後でなければ、後ろのブロックに続く -/
def Piece (last : Bool) (pos : Nat) (l : List Bool) (o o' : List UInt8) : Prop :=
  ∀ r o'', (if last then r = [] ∧ o'' = o' else Blocks (pos + l.length) r o' o'') →
    Blocks pos (l ++ r) o o''

theorem Piece.trans {last : Bool} {pos : Nat} {l1 l2 : List Bool} {o o1 o2 : List UInt8}
    (h1 : Piece false pos l1 o o1) (h2 : Piece last (pos + l1.length) l2 o1 o2) :
    Piece last pos (l1 ++ l2) o o2 := by
  intro r o'' h
  rw [List.append_assoc]
  refine h1 _ _ ?_
  rw [ite_eq_right (by decide)]
  refine h2 r o'' ?_
  cases last
  · rw [ite_eq_right (by decide)] at h ⊢
    rwa [List.length_append, ← Nat.add_assoc] at h
  · exact h

theorem piece_of_block (last : Bool) (pos type : Nat) (ht : type < 4) (b : List Bool)
    (o o' : List UInt8) (h : DeflateSpec.Block type (pos + 3) b o o') :
    Piece last pos (natBits last.toNat 1 ++ natBits type 2 ++ b) o o' := by
  intro r o'' hr
  cases last
  · rw [ite_eq_right (by decide)] at hr
    exact .more (num_spec 1 0 (by decide)) (num_spec 2 type ht) h hr
  · rw [ite_eq_left rfl] at hr
    obtain ⟨rfl, rfl⟩ := hr
    rw [List.append_nil]
    exact .final (num_spec 1 1 (by decide)) (num_spec 2 type ht) h

/-- 書いた内容は、仕様のブロックになっている -/
def Sound (last : Bool) (w w' : Writer) (o o' : List UInt8) : Prop :=
  ∃ l, Writes w w' l ∧ Piece last w.toBits.length l o o'

theorem Sound.trans {last : Bool} {w w1 w2 : Writer} {o o1 o2 : List UInt8}
    (h1 : Sound false w w1 o o1) (h2 : Sound last w1 w2 o1 o2) : Sound last w w2 o o2 := by
  obtain ⟨l1, a1, b1⟩ := h1
  obtain ⟨l2, a2, b2⟩ := h2
  have e : w1.toBits.length = w.toBits.length + l1.length := by rw [a1.1, List.length_append]
  exact ⟨l1 ++ l2, a1.trans a2, b1.trans (e ▸ b2)⟩

/-- データの先頭 `k` バイトを展開し終えた出力 -/
def done (data : ByteArray) (k : Nat) : List UInt8 := (data.data.toList.take k).reverse

theorem rev_extract (data : ByteArray) (k : Nat) : rev (data.extract 0 k) = done data k := by
  simp [rev, done, ByteArray.data_extract]

theorem slice_bits (data : ByteArray) (p n : Nat) (h : p + n ≤ data.size) :
    byteBits ((data.data.toList.drop p).take n)
      = (List.range' p n).flatMap fun i => natBits data[i]!.toNat 8 := by
  induction n generalizing p with
  | zero => simp [byteBits]
  | succ n ih =>
    have hp : p < data.data.toList.length := by simp; omega
    have hb : data[p]! = data.data.toList[p] := by
      rw [getElem!_pos data p (by omega)]; rfl
    rw [List.drop_eq_getElem_cons hp, List.take_succ_cons, List.range'_succ, List.flatMap_cons,
      ← ih (p + 1) (by omega), hb]
    rfl

theorem sound_stored_one (last : Bool) (data : ByteArray) (p n : Nat) (hn : n ≤ 65535)
    (hp : p + n ≤ data.size) (w : Writer) (hw : w.Ok) (hwn : w.n < 8) :
    Sound last w
      (writeBytes data p n
        ((w.put last.toNat 1 |>.put 0 2).align.put n 16 |>.put (65535 - n) 16))
      (done data p) (done data (p + n)) := by
  have hlast : last.toNat < 2 ^ 1 := by cases last <;> decide
  have a := put_writes hw last.toNat 1 hlast
  have b := a.trans (put_writes a.2.1 0 2 (by decide))
  have c := b.trans (align_writes b.2.1 b.2.2.1).1
  have d := c.trans (put_writes c.2.1 n 16 (by omega))
  have e := d.trans (put_writes d.2.1 (65535 - n) 16 (by omega))
  have f := e.trans (foldl_writes (fun w i => w.put data[i]!.toNat 8)
    (fun i => natBits data[i]!.toNat 8) (List.range' p n)
    (fun i _ w hw _ => put_writes hw _ 8 data[i]!.toNat_lt) _ e.2.1 e.2.2.1)
  have hpos : (w.put last.toNat 1 |>.put 0 2).n = (w.toBits.length + 3) % 8 := by
    have h1 := toBits_mod b.2.2.1
    have h2 : (w.put last.toNat 1 |>.put 0 2).toBits.length = w.toBits.length + 3 := by
      rw [b.1]; simp [List.length_append]
    omega
  rw [writeBytes_eq]
  refine ⟨_, f, ?_⟩
  have len : ((data.data.toList.drop p).take n).length = n := by
    simp only [List.length_take, List.length_drop, Array.length_toList, ByteArray.size_data]
    omega
  have blk : DeflateSpec.Block 0 (w.toBits.length + 3)
      (natBits 0 ((8 - (w.put last.toNat 1 |>.put 0 2).n) % 8) ++ natBits n 16
        ++ natBits (65535 - n) 16 ++ byteBits ((data.data.toList.drop p).take n))
      (done data p) (((data.data.toList.drop p).take n).reverse ++ done data p) := by
    refine .stored (len := n) (by rw [length_natBits]; omega) (by rw [length_natBits, hpos]; omega)
      (num_spec 16 n (by omega)) (num_spec 16 _ (by omega)) (by omega) len (byteBits_spec _)
  have o : ((data.data.toList.drop p).take n).reverse ++ done data p = done data (p + n) := by
    rw [done, done, List.take_add, List.reverse_append]
  rw [o, slice_bits data p n hp] at blk
  have := piece_of_block last w.toBits.length 0 (by decide) _ _ _ blk
  simpa only [List.append_assoc] using this

theorem writeStored_sound (last : Bool) (data : ByteArray) (p to_ : Nat) (hp : p ≤ to_)
    (ht : to_ ≤ data.size) (w : Writer) (hw : w.Ok) (hwn : w.n < 8) :
    Sound last w (writeStored data last.toNat p to_ w) (done data p) (done data to_) := by
  induction h : to_ - p using Nat.strongRecOn generalizing p w with
  | ind d ih =>
    rw [writeStored]
    by_cases hmore : p + min 65535 (to_ - p) < to_
    · rw [ite_eq_left hmore, ite_eq_right (show ¬ p + min 65535 (to_ - p) = to_ by omega)]
      have h1 := sound_stored_one false data p (min 65535 (to_ - p)) (by omega) (by omega) w hw hwn
      obtain ⟨l, a, b⟩ := h1
      exact Sound.trans ⟨l, a, b⟩
        (ih (to_ - (p + min 65535 (to_ - p))) (by omega) _ (by omega) _ a.2.1 a.2.2.1 rfl)
    · have e : p + min 65535 (to_ - p) = to_ := by omega
      rw [ite_eq_right hmore, ite_eq_left e]
      have := sound_stored_one last data p (min 65535 (to_ - p)) (by omega) (by omega) w hw hwn
      rwa [e] at this

theorem rfc_fixedLit : rfcOk fixedLitLengths = true := by native_decide
theorem rfc_fixedDist : rfcOk fixedDistLengths = true := by native_decide

set_option maxRecDepth 100000 in
theorem fixedLit_toList : fixedLitLengths.toList = DeflateSpec.fixedLit := by decide
theorem fixedDist_toList : fixedDistLengths.toList = DeflateSpec.fixedDist := by decide

theorem sound_fixed (last : Bool) (out : ByteArray) (ts : Array Token)
    (hv : Valid out ts.toList) (w : Writer) (hw : w.Ok) (hn : w.n < 8) :
    Sound last w
      (writeBody (w.put last.toNat 1 |>.put 1 2) fixedLitLengths fixedDistLengths ts)
      (rev out) (rev (ts.toList.foldl expandToken out)) := by
  have hlast : last.toNat < 2 ^ 1 := by cases last <;> decide
  have h256 : symOk fixedLitLengths 256 = true := symOk_fixedLit 256 (by simp)
  have hc := valid_fixed_coded ts.toList out hv
  have a := put_writes hw last.toNat 1 hlast
  have b := a.trans (put_writes a.2.1 1 2 (by decide))
  have c := b.trans
    (writeBody_writes check_fixedLit check_fixedDist h256 hv hc b.2.1 b.2.2.1)
  have body := body_spec rfc_fixedLit rfc_fixedDist h256 ts.toList out hv hc
  have e1 := fixedLit_toList
  have e2 := fixedDist_toList
  rw [e1, e2] at body
  exact ⟨_, c, piece_of_block last w.toBits.length 1 (by decide) _ _ _
    (.fixed (e1 ▸ rfc_valid rfc_fixedLit) (e2 ▸ rfc_valid rfc_fixedDist) body)⟩

theorem sound_dynamic (last : Bool) (out : ByteArray) (ts : Array Token) (p : Plan)
    (hp : planOk p ts = true) (hr : rfcPlan p = true) (hv : Valid out ts.toList)
    (w : Writer) (hw : w.Ok) (hn : w.n < 8) :
    Sound last w
      (writeBody (writeTables (w.put last.toNat 1 |>.put 2 2) p) p.litLen p.distLen ts)
      (rev out) (rev (ts.toList.foldl expandToken out)) := by
  have hlast : last.toNat < 2 ^ 1 := by cases last <;> decide
  obtain ⟨hwt, _, hcl, hcd, h256, hc⟩ := plan_spec p ts hp
  obtain ⟨tab, rl, rd⟩ := tables_spec p ts hp hr
  have a := put_writes hw last.toNat 1 hlast
  have b := a.trans (put_writes a.2.1 2 2 (by decide))
  have c := b.trans (hwt _ b.2.1 b.2.2.1)
  have d := c.trans (writeBody_writes hcl hcd h256 hv hc c.2.1 c.2.2.1)
  have body := body_spec rl rd h256 ts.toList out hv hc
  have := piece_of_block last w.toBits.length 2 (by decide) _ _ _
    (.dynamic tab (rfc_valid rl) (rfc_valid rd) body)
  exact ⟨_, d, by simpa only [List.append_assoc] using this⟩

theorem writeBlock_sound (last : Bool) (data : ByteArray) (ts : Array Token) (from_ to_ : Nat)
    (hft : from_ ≤ to_) (ht : to_ ≤ data.size)
    (hv : Valid (data.extract 0 from_) ts.toList)
    (hexp : ts.toList.foldl expandToken (data.extract 0 from_) = data.extract 0 to_)
    (w : Writer) (hw : w.Ok) (hn : w.n < 8) :
    Sound last w (writeBlock w data ts from_ to_ last.toNat) (done data from_) (done data to_) := by
  have stored := writeStored_sound last data from_ to_ hft ht w hw hn
  unfold writeBlock
  dsimp only
  split
  · exact stored
  · split
    · rename_i hcond
      rw [Bool.and_eq_true] at hcond
      have hp := hcond.2
      rw [Bool.and_eq_true] at hp
      have := sound_dynamic last _ ts _ hp.1 hp.2 hv w hw hn
      rwa [hexp, rev_extract, rev_extract] at this
    · split
      · exact stored
      · have := sound_fixed last _ ts hv w hw hn
        rwa [hexp, rev_extract, rev_extract] at this

theorem deflateBlocks_sound (data : ByteArray) (tokens : Array Token) (start from_ : Nat)
    (hf : from_ ≤ data.size)
    (hv : Valid (data.extract 0 from_) (tokens.toList.drop start))
    (hexp : (tokens.toList.drop start).foldl expandToken (data.extract 0 from_) = data)
    (w : Writer) (hw : w.Ok) (hn : w.n < 8) :
    Sound true w (deflateBlocks data tokens start from_ w) (done data from_)
      (done data data.size) := by
  induction h : tokens.size - start using Nat.strongRecOn generalizing start from_ w with
  | ind d ih =>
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
      have := writeBlock_sound true data (tokens.extract start (start + blockTokens)) from_
        (from_ + ((ts.take blockTokens).map tokenSize).sum) (by omega) hle
        (by rw [hchunkList]; exact hv'.1) (by rw [hchunkList]; exact hchunk) w hw hn
      have eq : from_ + ((ts.take blockTokens).map tokenSize).sum = data.size := by
        have := congrArg ByteArray.size hend
        rw [ByteArray.size_extract] at this
        omega
      rw [eq] at this ⊢
      exact this
    · rw [ite_eq_right hlast]
      have h1 := writeBlock_sound false data (tokens.extract start (start + blockTokens)) from_
        (from_ + ((ts.take blockTokens).map tokenSize).sum) (by omega) hle
        (by rw [hchunkList]; exact hv'.1) (by rw [hchunkList]; exact hchunk) w hw hn
      obtain ⟨l, a, b⟩ := h1
      refine Sound.trans ⟨l, a, b⟩ ?_
      rw [hchunk, hrestList] at hv' hexp'
      exact ih (tokens.size - (start + blockTokens)) (by simp only [blockTokens] at hlast ⊢; omega)
        (start + blockTokens) _ hle hv'.2 hexp' _ a.2.1 a.2.2.1 rfl

/-! ## zlib の枠 -/

theorem adler_spec (b : ByteArray) (i n : Nat) (s1 s2 : UInt32) (h : i + n ≤ b.size)
    (h1 : s1.toNat < 65521) (h2 : s2.toNat < 65521) :
    Adler ((b.data.toList.drop i).take n) s1.toNat s2.toNat (adlerFrom b i n s1 s2).toNat := by
  induction n generalizing i s1 s2 with
  | zero =>
    have e : ((s2 <<< 16) ||| s1).toNat = s2.toNat * 2 ^ 16 + s1.toNat := by
      rw [UInt32.toNat_or, UInt32.toNat_shiftLeft]
      have s16 : (16 : UInt32).toNat % 32 = 16 := rfl
      rw [s16, Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega),
        ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]
    simp only [List.take_zero, adlerFrom]
    rw [e]; exact .nil
  | succ n ih =>
    have hi : i < b.data.toList.length := by simp; omega
    have hb : b[i]! = b.data.toList[i] := by
      rw [getElem!_pos b i (by omega)]; rfl
    have hlt := b.data.toList[i].toNat_lt
    have m : (65521 : UInt32).toNat = 65521 := rfl
    have t1 : ((s1 + b[i]!.toUInt32) % 65521).toNat = (s1.toNat + b.data.toList[i].toNat) % 65521 := by
      rw [UInt32.toNat_mod, UInt32.toNat_add, UInt8.toNat_toUInt32, hb, m,
        Nat.mod_eq_of_lt (show s1.toNat + b.data.toList[i].toNat < 2 ^ 32 by omega)]
    have t2 : ((s2 + (s1 + b[i]!.toUInt32) % 65521) % 65521).toNat
        = (s2.toNat + (s1.toNat + b.data.toList[i].toNat) % 65521) % 65521 := by
      rw [UInt32.toNat_mod, UInt32.toNat_add, t1, m,
        Nat.mod_eq_of_lt (show s2.toNat + _ < 2 ^ 32 by omega)]
    rw [List.drop_eq_getElem_cons hi, List.take_succ_cons, adlerFrom]
    refine .cons ?_
    rw [← t2, ← t1]
    exact ih (i + 1) _ _ (by omega) (by rw [t1]; omega) (by rw [t2]; omega)

theorem adler32_spec (b : ByteArray) : Adler b.data.toList 1 0 (adler32 b).toNat := by
  have h := adler_spec b 0 b.size 1 0 (by omega) (by decide) (by decide)
  rwa [List.drop_zero, List.take_of_length_le (by simp)] at h

/-- どんなデータでも、データと圧縮結果は仕様の関係にある -/
theorem compress_sound (data : ByteArray) :
    DeflateSpec.Zlib data.data.toList (compress data).data.toList := by
  let w0 : Writer := { out := ByteArray.empty.push 0x78 |>.push 0x9c }
  have e0 : data.extract 0 0 = ByteArray.empty := by simp
  have h := deflateBlocks_sound data (tokenize data) 0 0 (Nat.zero_le _)
    (by rw [e0, List.drop_zero]; exact valid_tokenize data)
    (by rw [e0, List.drop_zero]; exact foldl_tokenize data) w0 (Nat.two_pow_pos 0)
    (show (0 : Nat) < 8 by decide)
  obtain ⟨l, a, piece⟩ := h
  have hbits0 : w0.toBits = byteBits [0x78, 0x9c] := by rfl
  have h16 : w0.toBits.length = 16 := by rw [hbits0, length_byteBits]; rfl
  have blocks := piece [] (done data data.size) ⟨rfl, rfl⟩
  rw [List.append_nil, h16] at blocks
  have blocks := blocks_shift (q := 0) blocks rfl
  unfold compress
  dsimp only
  generalize hw : deflateBlocks data (tokenize data) 0 0 w0 = w' at a
  have al := align_writes a.2.1 a.2.2.1
  have all := a.trans al.1
  obtain ⟨tail, htail⟩ := all.2.2.2
  have hout : w'.align.out.data.toList = (0x78 : UInt8) :: (0x9c : UInt8) :: tail := by
    rw [← htail]; rfl
  have hbits : byteBits tail = l ++ natBits 0 ((8 - w'.n) % 8) := by
    have h := all.1
    have e : w'.align.toBits = byteBits w'.align.out.data.toList := by
      rw [Writer.toBits, al.2]; simp [natBits]
    have split : byteBits ((0x78 : UInt8) :: (0x9c : UInt8) :: tail)
        = byteBits [0x78, 0x9c] ++ byteBits tail := by
      rw [← byteBits_append]; rfl
    rw [e, hout, split, hbits0] at h
    exact List.append_cancel_left h
  have hbytes : (pushBe32 w'.align.out (adler32 data)).data.toList
      = (0x78 : UInt8) :: (0x9c : UInt8) :: (tail ++ (Hlang.Png.be (adler32 data)).data.toList) := by
    rw [Hlang.Png.pushBe32_eq, ByteArray.data_append, Array.toList_append, hout]
    rfl
  have hdone : done data data.size = data.data.toList.reverse := by
    rw [done, List.take_of_length_le (by simp)]
  rw [hbytes]
  refine .mk (bits := l) (padding := natBits 0 ((8 - w'.n) % 8))
    (out := data.data.toList.reverse) (sum := (adler32 data).toNat)
    (by decide) (by decide) (by decide) (hbits ▸ byteBits_spec tail)
    (by rw [length_natBits]; omega) ?_ (by rw [List.reverse_reverse]) (adler32_spec data)
    (Hlang.Png.be_spec _)
  have : done data 0 = [] := rfl
  rwa [this, hdone] at blocks

end Hlang.Zlib
