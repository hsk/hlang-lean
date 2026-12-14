import Hlang.PngStep
import Hlang.PngSpecProofs

/-!
`Hlang.PngStep` の操作的意味論についての証明。

* `Hlang.Png.encode_runs`: 実装の書き出しは、遷移の列の 1 つになっている
* `Hlang.PngStep.encodes_sound`: 遷移で作ったファイルは、どれも形の仕様 `PngSpec.Png` を満たす
-/

namespace Hlang.PngStep

open Hlang.PngSpec (Line Scanlines)
open Hlang.DeflateSpec

theorem Star.trans {α : Type} {r : α → α → Prop} {a b c : α} (h : Star r a b) (h' : Star r b c) :
    Star r a c := by
  induction h with
  | refl => exact h'
  | head s _ ih => exact .head s (ih h')

theorem Star.one {α : Type} {r : α → α → Prop} {a b : α} (h : r a b) : Star r a b :=
  .head h .refl

/-! ## 遷移で作ったものは、形の仕様を満たす -/

/-- 状態 `s` から書き足される `suffix` が、満たすべきこと -/
def FGood : FState → List UInt8 → Prop
  | .rows rows prior _, suffix => Scanlines rows prior suffix
  | .line f xs as bs cs row rows _, suffix =>
      ∃ l r, suffix = l ++ r ∧ Line f xs as bs cs l ∧ Scanlines rows row r

def FState.out : FState → List UInt8
  | .rows _ _ out => out
  | .line _ _ _ _ _ _ _ out => out

theorem fstar_sound {s f : FState} (h : Star FStep s f) {prior raw : List UInt8}
    (e : f = .rows [] prior raw) : ∃ suffix, raw = s.out ++ suffix ∧ FGood s suffix := by
  induction h with
  | refl =>
    subst e
    exact ⟨[], by simp [FState.out], .nil⟩
  | head step _ ih =>
    obtain ⟨suffix, hr, good⟩ := ih e
    cases step with
    | start hf =>
      obtain ⟨l, r, rfl, line, rest⟩ := good
      exact ⟨_ :: (l ++ r), by simpa [FState.out] using hr, .cons hf line rest⟩
    | @byte f x xs a as b bs c cs p row rows out hp =>
      obtain ⟨l, r, rfl, line, rest⟩ := good
      exact ⟨(x - p) :: (l ++ r), by simpa [FState.out] using hr, (x - p) :: l, r, rfl,
        .cons hp line, rest⟩
    | finish => exact ⟨suffix, hr, [], suffix, rfl, .nil, good⟩

theorem expands_snoc {ts : List Token} {h h1 h2 : List UInt8} (a : Expands ts h h1)
    {us : List Token} (b : Expands us h1 h2) : Expands (ts ++ us) h h2 := by
  induction a with
  | nil => exact b
  | lit _ ih => exact .lit (ih b)
  | copy c _ ih => exact .copy c (ih b)

theorem lstar_sound {s f : LState} (h : Star LStep s f) (e : f.input = []) :
    ∃ new, f.tokens = s.tokens ++ new ∧ f.hist = s.input.reverse ++ s.hist ∧
      Expands new s.hist f.hist := by
  induction h with
  | refl => exact ⟨[], by simp, by simp [e], .nil⟩
  | head step _ ih =>
    obtain ⟨new, ht, hh, ex⟩ := ih e
    cases step with
    | literal =>
      exact ⟨_ :: new, by simpa using ht, by simpa using hh, .lit ex⟩
    | copy _ _ _ _ _ c =>
      exact ⟨_ :: new, by simpa using ht, by simpa using hh, .copy c ex⟩

theorem copy_det {n back : Nat} {o a b : List UInt8} (x : Copy n back o a) (y : Copy n back o b) :
    a = b := by
  induction x with
  | zero => cases y; rfl
  | succ _ g _ ih =>
    cases y with
    | succ _ g' rest =>
      rw [g] at g'
      injection g' with g'
      subst g'
      exact ih rest

theorem expands_det {ts : List Token} {h a b : List UInt8} (x : Expands ts h a)
    (y : Expands ts h b) : a = b := by
  induction x with
  | nil => cases y; rfl
  | lit _ ih => cases y with | lit y => exact ih y
  | copy c _ ih =>
    cases y with
    | copy c' y =>
      cases copy_det c c'
      exact ih y

/-- 書き終えるまでに、残りのバイトとトークンがちょうど出力される -/
theorem bstar_expands {s f : BState} (h : Star BStep s f) (et : f.tokens = [])
    (ep : f.pending = []) : Expands s.tokens (s.pending.reverse ++ s.hist) f.hist := by
  induction h with
  | refl => rw [et, ep]; exact .nil
  | head step _ ih =>
    have next := ih et ep
    cases step with
    | fixed => exact next
    | dynamic => exact next
    | literal => exact .lit next
    | copy _ _ _ _ _ _ _ _ _ _ c => exact .copy c next
    | stop => exact next
    | take _ ex =>
      simp only [List.reverse_nil, List.nil_append] at next ⊢
      exact expands_snoc ex next
    | stored => simpa [List.reverse_append, List.append_assoc] using next

/-- 状態 `s` から書き足される `suffix` が、満たすべきこと -/
def BGood (s : BState) (suffix : List Bool) (final : List UInt8) : Prop :=
  match s.mode with
  | .done => suffix = [] ∧ final = s.hist
  | .idle => Blocks s.bits.length suffix s.hist final
  | .inBlock lit dist last =>
      ∃ b r h1, suffix = b ++ r ∧ Body lit dist b s.hist h1 ∧
        if last then r = [] ∧ final = h1 else Blocks (s.bits.length + b.length) r h1 final

/-- ハフマン符号のブロックを始めた後の性質から、切れ目での性質を得る -/
theorem open_block {type pos : Nat} (last : Bool) {f t table b r : List Bool}
    {o h1 final : List UInt8} (hf : Num 1 last.toNat f) (ht : Num 2 type t)
    (blk : Block type (pos + 3) (table ++ b) o h1)
    (rest : if last then r = [] ∧ final = h1
      else Blocks (pos + (f ++ t ++ (table ++ b)).length) r h1 final) :
    Blocks pos (f ++ t ++ table ++ (b ++ r)) o final := by
  have e : f ++ t ++ table ++ (b ++ r) = f ++ t ++ (table ++ b) ++ r := by
    simp [List.append_assoc]
  rw [e]
  cases last
  · exact .more hf ht blk rest
  · obtain ⟨rfl, rfl⟩ := rest
    rw [List.append_nil]
    exact .final hf ht blk

theorem num_length {n v : Nat} {l : List Bool} (h : Num n v l) : l.length = n := by
  induction h with
  | zero => rfl
  | succ _ _ ih => simp [ih]

theorem bstar_sound {s f : BState} (h : Star BStep s f) (em : f.mode = .done)
    (et : f.tokens = []) (ep : f.pending = []) :
    ∃ suffix, f.bits = s.bits ++ suffix ∧ BGood s suffix f.hist := by
  induction h with
  | refl =>
    refine ⟨[], by simp, ?_⟩
    unfold BGood
    rw [em]
    exact ⟨rfl, rfl⟩
  | head step _ ih =>
    obtain ⟨suffix, hb, good⟩ := ih em et ep
    cases step with
    | fixed last v1 v2 hf ht =>
      obtain ⟨b, r, h1, rfl, body, rest⟩ := good
      have lf := num_length hf
      have lt := num_length ht
      refine ⟨_ ++ _ ++ [] ++ (b ++ r), by simpa [List.append_assoc] using hb, ?_⟩
      exact open_block (table := []) (b := b) (r := r) last hf ht (.fixed v1 v2 body) (by
        cases last
        · have e : ∀ n : Nat, 1 + (2 + n) = 3 + n := fun n => by omega
          simpa [List.length_append, lf, lt, e, Nat.add_assoc] using rest
        · exact rest)
    | dynamic last tab v1 v2 hf ht =>
      obtain ⟨b, r, h1, rfl, body, rest⟩ := good
      have lf := num_length hf
      have lt := num_length ht
      refine ⟨_ ++ _ ++ _ ++ (b ++ r), by simpa [List.append_assoc] using hb, ?_⟩
      exact open_block (b := b) (r := r) last hf ht (.dynamic tab v1 v2 body) (by
        cases last
        · simpa [List.length_append, lf, lt, Nat.add_assoc] using rest
        · exact rest)
    | @literal lit dist last b ts hist bits code cw =>
      obtain ⟨bd, r, h1, rfl, body, rest⟩ := good
      have lt : b.toNat < 256 := b.toNat_lt
      have back : b.toNat.toUInt8 = b := by simp
      refine ⟨code ++ (bd ++ r), by simpa [List.append_assoc] using hb, code ++ bd, r, h1,
        by simp, .literal lt cw (back.symm ▸ body), ?_⟩
      cases last
      · simpa [List.length_append, Nat.add_assoc] using rest
      · exact rest
    | @copy lit dist last len d ts hist hist1 bits s base extra code v x distBase distExtra dcode
        dv y hs hl cw hx hd dcw hy hlen _ hle c =>
      obtain ⟨bd, r, h1, rfl, body, rest⟩ := good
      subst hlen
      refine ⟨code ++ x ++ dcode ++ y ++ (bd ++ r), by simpa [List.append_assoc] using hb,
        code ++ x ++ dcode ++ y ++ bd, r, h1, by simp,
        .copy hs hl cw hx hd dcw hy hle c body, ?_⟩
      cases last
      · simpa [List.length_append, Nat.add_assoc] using rest
      · exact rest
    | @stop lit dist last ts hist bits code cw =>
      refine ⟨code ++ suffix, by simpa [List.append_assoc] using hb, code, suffix, hist, rfl,
        .stop cw, ?_⟩
      cases last
      · simpa [BGood, Mode.after, List.length_append] using good
      · simpa [BGood, Mode.after] using good
    | take _ _ => exact ⟨suffix, hb, good⟩
    | @stored ts data rest' hist bits f t pad len nlen l n d last _ hf ht hp hm hl hn hsum hlen
        hbytes =>
      have lf := num_length hf
      have lt := num_length ht
      have blk : Block 0 (bits.length + 3) (pad ++ l ++ n ++ d) hist (data.reverse ++ hist) :=
        .stored hp hm hl hn hsum hlen hbytes
      refine ⟨f ++ t ++ (pad ++ l ++ n ++ d) ++ suffix,
        by simpa [List.append_assoc] using hb, ?_⟩
      cases last
      · simp only [BGood, Mode.after] at good ⊢
        refine .more hf ht blk ?_
        simpa [List.length_append, Nat.add_assoc] using good
      · simp only [BGood, Mode.after] at good ⊢
        obtain ⟨rfl, e⟩ := good
        rw [List.append_nil, e]
        exact .final hf ht blk

/-- 遷移で作ったファイルは、どれも形の仕様を満たす -/
theorem encodes_sound {w h : Nat} {rgba file : List UInt8} (e : Encodes w h rgba file) :
    PngSpec.Png DeflateSpec.Zlib w h rgba file := by
  cases e with
  | @mk rows prior raw hist ts hist' bits pad data sum adler wb hb ihdr idat iend hw hh hmax hlen
      hrows hf hl hbk hpad hbytes hadler hsum hwb hhb c1 c2 c3 =>
    obtain ⟨suffix, hraw, good⟩ := fstar_sound hf rfl
    have hraw : raw = suffix := by simpa [FState.out] using hraw
    subst hraw
    obtain ⟨new, ht, hhist, ex⟩ := lstar_sound hl rfl
    have ht : ts = new := by simpa using ht
    have hhist : hist = raw.reverse := by simpa using hhist
    subst ht hhist
    have ex2 := bstar_expands hbk rfl rfl
    have final : hist' = raw.reverse := expands_det (by simpa using ex2) ex
    obtain ⟨sfx, hbits, bgood⟩ := bstar_sound hbk rfl rfl rfl
    have hbits : bits = sfx := by simpa using hbits
    subst hbits final
    have z : DeflateSpec.Zlib raw (0x78 :: 0x9c :: (data ++ adler)) :=
      .mk (by decide) (by decide) (by decide) hbytes hpad bgood (by simp) hadler hsum
    exact .mk hw hh hmax hlen hwb hhb c1 (.one c2) c3 z hrows good

/-! ## 仕様の規則から、遷移の列を作る -/

theorem line_runs {f : Nat} {xs as bs cs l : List UInt8} (h : Line f xs as bs cs l)
    (row : List UInt8) (rows : List (List UInt8)) (out : List UInt8) :
    Star FStep (.line f xs as bs cs row rows out) (.rows rows row (out ++ l)) := by
  induction h generalizing out with
  | nil => rw [List.append_nil]; exact .one .finish
  | @cons x xs a as b bs c cs v ys p _ ih =>
    refine .head (.byte p) ?_
    have := ih (out ++ [x - v])
    rwa [List.append_assoc] at this

theorem scanlines_runs {rows : List (List UInt8)} {prior raw : List UInt8}
    (h : Scanlines rows prior raw) (out : List UInt8) :
    ∃ last, Star FStep (.rows rows prior out) (.rows [] last (out ++ raw)) := by
  induction h generalizing out with
  | @nil prior => exact ⟨prior, by rw [List.append_nil]; exact .refl⟩
  | @cons row rows prior f line rest hf hl _ ih =>
    obtain ⟨last, r⟩ := ih (out ++ [f.toUInt8] ++ line)
    refine ⟨last, .head (.start hf) ((line_runs hl row rows _).trans ?_)⟩
    simpa [List.append_assoc] using r

end Hlang.PngStep

namespace Hlang.Zlib

open Hlang.PngStep (Star LStep BStep BState Mode Expands)
open Hlang.DeflateSpec (Num ByteBits Codeword Copy)

/-! ## LZ77 の実装は、遷移の列になる -/

def toTok (t : Token) : PngStep.Token :=
  if t.back = 0 then .lit t.len.toUInt8 else .copy t.len t.back

theorem copyBack_toList (out : ByteArray) (back len : Nat) :
    ∃ chunk, (copyBack out back len).data.toList = out.data.toList ++ chunk ∧
      rev (copyBack out back len) = chunk.reverse ++ rev out := by
  obtain ⟨chunk, h⟩ := copyBack_prefix out back len
  exact ⟨chunk, h.symm, by simp [rev, ← h]⟩

theorem lz_runs (ts : List Token) (out : ByteArray) (hv : Valid out ts)
    (acc : List PngStep.Token) :
    ∃ s, (ts.foldl expandToken out).data.toList = out.data.toList ++ s ∧
      Star LStep ⟨s, rev out, acc⟩ ⟨[], rev (ts.foldl expandToken out), acc ++ ts.map toTok⟩ := by
  induction ts generalizing out acc with
  | nil => exact ⟨[], by simp, by simpa using Star.refl⟩
  | cons t ts ih =>
    have ht := hv.1
    unfold TokenOk at ht
    obtain ⟨s, hs, run⟩ := ih (expandToken out t) hv.2 (acc ++ [toTok t])
    rw [List.foldl_cons, List.map_cons]
    rw [List.append_assoc, List.singleton_append] at run
    by_cases h0 : t.back = 0
    · have ex : expandToken out t = out.push t.len.toUInt8 := by
        unfold expandToken; rw [ite_eq_left h0]
      have tok : toTok t = .lit t.len.toUInt8 := by unfold toTok; rw [ite_eq_left h0]
      rw [ex, rev_push] at run
      rw [ex] at hs ⊢
      rw [tok] at run ⊢
      exact ⟨t.len.toUInt8 :: s, by rw [hs]; simp [ByteArray.data_push], .head .literal run⟩
    · rw [ite_eq_right h0] at ht
      have ex : expandToken out t = copyBack out t.back t.len := by
        unfold expandToken; rw [ite_eq_right h0]
      have tok : toTok t = .copy t.len t.back := by unfold toTok; rw [ite_eq_right h0]
      obtain ⟨chunk, hc, hr⟩ := copyBack_toList out t.back t.len
      have cp := copy_spec t.back t.len out (by omega) ht.2.2.2
      rw [hr] at cp
      rw [ex, hr] at run
      rw [ex] at hs ⊢
      rw [tok] at run ⊢
      exact ⟨chunk ++ s, by rw [hs, hc, List.append_assoc],
        .head (.copy ht.1 ht.2.1 (by omega) ht.2.2.1 (by simpa [rev] using ht.2.2.2) cp) run⟩

theorem expands_valid (ts : List Token) (out : ByteArray) (hv : Valid out ts) :
    Expands (ts.map toTok) (rev out) (rev (ts.foldl expandToken out)) := by
  induction ts generalizing out with
  | nil => exact .nil
  | cons t ts ih =>
    have ht := hv.1
    unfold TokenOk at ht
    have rest := ih _ hv.2
    rw [List.foldl_cons, List.map_cons]
    by_cases h0 : t.back = 0
    · have ex : expandToken out t = out.push t.len.toUInt8 := by
        unfold expandToken; rw [ite_eq_left h0]
      have tok : toTok t = .lit t.len.toUInt8 := by unfold toTok; rw [ite_eq_left h0]
      rw [ex, rev_push] at rest
      rw [ex, tok]
      exact .lit rest
    · rw [ite_eq_right h0] at ht
      have ex : expandToken out t = copyBack out t.back t.len := by
        unfold expandToken; rw [ite_eq_right h0]
      have tok : toTok t = .copy t.len t.back := by unfold toTok; rw [ite_eq_right h0]
      rw [ex] at rest ⊢
      rw [tok]
      exact .copy (copy_spec t.back t.len out (by omega) ht.2.2.2) rest

/-! ## ブロックを書く実装は、遷移の列になる -/

theorem tokens_runs {litLen distLen : Array Nat} (hl : rfcOk litLen = true)
    (hd : rfcOk distLen = true) (last : Bool) (ts : List Token) (out : ByteArray)
    (hv : Valid out ts) (hc : ∀ t ∈ ts, tokenCoded litLen distLen t = true)
    (rest : List PngStep.Token) (bits : List Bool) :
    Star BStep
      ⟨.inBlock litLen.toList distLen.toList last, ts.map toTok ++ rest, [], rev out, bits⟩
      ⟨.inBlock litLen.toList distLen.toList last, rest, [], rev (ts.foldl expandToken out),
        bits ++ ts.flatMap (tokenBits litLen distLen)⟩ := by
  induction ts generalizing out bits with
  | nil => simpa using Star.refl
  | cons t ts ih =>
    have next := ih _ hv.2 (fun x hx => hc x (by simp [hx]))
      (bits ++ tokenBits litLen distLen t)
    rw [List.append_assoc] at next
    have ht := hv.1
    have hct := hc t (by simp)
    unfold TokenOk at ht
    unfold tokenCoded at hct
    rw [List.foldl_cons, List.map_cons, List.cons_append, List.flatMap_cons]
    by_cases h0 : t.back = 0
    · rw [ite_eq_left h0] at ht hct
      have ex : expandToken out t = out.push t.len.toUInt8 := by
        unfold expandToken; rw [ite_eq_left h0]
      have tok : toTok t = .lit t.len.toUInt8 := by unfold toTok; rw [ite_eq_left h0]
      have val : t.len.toUInt8.toNat = t.len := by simp; omega
      have eb : tokenBits litLen distLen t = codeword litLen t.len := by
        unfold tokenBits; rw [ite_eq_left h0]
      rw [ex, rev_push, eb] at next
      rw [ex, tok, eb]
      exact .head (.literal (val.symm ▸ rfc_codeword hl hct)) next
    · rw [ite_eq_right h0] at ht hct
      rw [Bool.and_eq_true] at hct
      obtain ⟨l1, l2, l3⟩ := lenCode_ok t.len (by rw [List.mem_range'_1]; omega)
      obtain ⟨d1, d2, d3⟩ := distCode_ok t.back (by rw [List.mem_range'_1]; omega)
      have ex : expandToken out t = copyBack out t.back t.len := by
        unfold expandToken; rw [ite_eq_right h0]
      have tok : toTok t = .copy t.len t.back := by unfold toTok; rw [ite_eq_right h0]
      have edist : distBase[codeFor distBase t.back]! + (t.back - distBase[codeFor distBase t.back]!)
          = t.back := by omega
      have step : BStep
          ⟨.inBlock litLen.toList distLen.toList last, toTok t :: (ts.map toTok ++ rest), [],
            rev out, bits⟩
          ⟨.inBlock litLen.toList distLen.toList last, ts.map toTok ++ rest, [],
            rev (copyBack out t.back t.len), bits ++ tokenBits litLen distLen t⟩ := by
        have eb : bits ++ tokenBits litLen distLen t
            = bits ++ codeword litLen (257 + codeFor lenBase t.len)
              ++ natBits (t.len - lenBase[codeFor lenBase t.len]!) lenExtra[codeFor lenBase t.len]!
              ++ codeword distLen (codeFor distBase t.back)
              ++ natBits (t.back - distBase[codeFor distBase t.back]!)
                  distExtra[codeFor distBase t.back]! := by
          unfold tokenBits; rw [ite_eq_right h0]; simp [List.append_assoc]
        have cp := copy_spec t.back t.len out (by omega) ht.2.2.2
        rw [eb, tok]
        conv => lhs; rw [← edist]
        refine .copy (s := 257 + codeFor lenBase t.len) (by omega)
          (by rw [Nat.add_sub_cancel_left]; exact lenCodes_spec _ l1)
          (rfc_codeword hl hct.1) (num_spec _ _ l3) (distCodes_spec _ d1) (rfc_codeword hd hct.2)
          (num_spec _ _ d3) (by omega) (by omega)
          (by rw [edist]; simpa [rev] using ht.2.2.2) ?_
        rw [edist]
        exact cp
      rw [ex] at next ⊢
      exact .head step next

/-- ハフマン符号のブロックの中身と終端 -/
theorem body_runs {litLen distLen : Array Nat} (hl : rfcOk litLen = true)
    (hd : rfcOk distLen = true) (h256 : symOk litLen 256 = true) (last : Bool) (ts : List Token)
    (out : ByteArray) (hv : Valid out ts) (hc : ∀ t ∈ ts, tokenCoded litLen distLen t = true)
    (rest : List PngStep.Token) (bits : List Bool) :
    Star BStep
      ⟨.inBlock litLen.toList distLen.toList last, ts.map toTok ++ rest, [], rev out, bits⟩
      ⟨Mode.after last, rest, [], rev (ts.foldl expandToken out),
        bits ++ bodyBits litLen distLen ts⟩ := by
  refine (tokens_runs hl hd last ts out hv hc rest bits).trans (.one ?_)
  unfold bodyBits
  rw [← List.append_assoc]
  exact .stop (rfc_codeword hl h256)

/-- データの `p..q` のバイト -/
def slice (data : ByteArray) (p q : Nat) : List UInt8 := (data.data.toList.drop p).take (q - p)

theorem done_slice (data : ByteArray) (p q : Nat) (h : p ≤ q) :
    (slice data p q).reverse ++ done data p = done data q := by
  unfold slice done
  rw [← List.reverse_append, ← List.take_add]
  congr 2
  omega

/-- 実装が `w` から `w'` まで書いた分は、状態 `a` から `b` への遷移の列になる -/
def Runs (w w' : Writer) (a b : List Bool → BState) : Prop :=
  ∃ l, Writes w w' l ∧ ∀ bits : List Bool, bits.length % 8 = w.toBits.length % 8 →
    Star BStep (a bits) (b (bits ++ l))

theorem Runs.trans {w w1 w2 : Writer} {a b c : List Bool → BState} (x : Runs w w1 a b)
    (y : Runs w1 w2 b c) : Runs w w2 a c := by
  obtain ⟨l1, w1', r1⟩ := x
  obtain ⟨l2, w2', r2⟩ := y
  refine ⟨l1 ++ l2, w1'.trans w2', fun bits hb => ?_⟩
  have := r2 (bits ++ l1) (by rw [w1'.1, List.length_append, List.length_append]; omega)
  rw [List.append_assoc] at this
  exact (r1 bits hb).trans this

theorem stored_one_runs (last : Bool) (data : ByteArray) (p n q : Nat) (hn : n ≤ 65535)
    (hpq : p + n ≤ q) (hq : q ≤ data.size) (w : Writer) (hw : w.Ok) (hwn : w.n < 8)
    (rest : List PngStep.Token) :
    Runs w
      (writeBytes data p n
        ((w.put last.toNat 1 |>.put 0 2).align.put n 16 |>.put (65535 - n) 16))
      (fun bits => ⟨.idle, rest, slice data p q, done data p, bits⟩)
      (fun bits => ⟨Mode.after last, rest, slice data (p + n) q, done data (p + n), bits⟩) := by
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
  refine ⟨_, f, fun bits hb => .one ?_⟩
  have len : (slice data p (p + n)).length = n := by
    simp only [slice, List.length_take, List.length_drop, Array.length_toList, ByteArray.size_data]
    omega
  have split : slice data p q = slice data p (p + n) ++ slice data (p + n) q := by
    unfold slice
    rw [show q - p = n + (q - (p + n)) by omega, List.take_add, List.drop_drop,
      show p + n - p = n by omega]
  have bytes : (List.range' p n).flatMap (fun i => natBits data[i]!.toNat 8)
      = byteBits (slice data p (p + n)) := by
    unfold slice
    rw [show p + n - p = n by omega, slice_bits data p n (by omega)]
  have step := BStep.stored (ts := rest) (data := slice data p (p + n))
    (rest := slice data (p + n) q) (hist := done data p) (bits := bits)
    (pad := natBits 0 ((8 - (w.put last.toNat 1 |>.put 0 2).n) % 8)) (len := n) (nlen := 65535 - n)
    last (by omega) (num_spec 1 _ hlast) (num_spec 2 0 (by decide))
    (by rw [length_natBits]; omega) (by rw [length_natBits, hpos]; omega)
    (num_spec 16 n (by omega)) (num_spec 16 _ (by omega)) (by omega) len (byteBits_spec _)
  rw [← split, done_slice data p (p + n) (by omega)] at step
  simpa only [bytes, List.append_assoc] using step

theorem writeStored_runs (last : Bool) (data : ByteArray) (p to_ : Nat) (hp : p ≤ to_)
    (ht : to_ ≤ data.size) (w : Writer) (hw : w.Ok) (hwn : w.n < 8) (rest : List PngStep.Token) :
    Runs w (writeStored data last.toNat p to_ w)
      (fun bits => ⟨.idle, rest, slice data p to_, done data p, bits⟩)
      (fun bits => ⟨Mode.after last, rest, [], done data to_, bits⟩) := by
  induction h : to_ - p using Nat.strongRecOn generalizing p w with
  | ind d ih =>
    have empty : slice data to_ to_ = [] := by simp [slice]
    rw [writeStored]
    by_cases hmore : p + min 65535 (to_ - p) < to_
    · rw [ite_eq_left hmore, ite_eq_right (show ¬ p + min 65535 (to_ - p) = to_ by omega)]
      have h1 := stored_one_runs false data p (min 65535 (to_ - p)) to_ (by omega) (by omega) ht
        w hw hwn rest
      obtain ⟨l, a, r⟩ := h1
      exact Runs.trans ⟨l, a, r⟩
        (ih (to_ - (p + min 65535 (to_ - p))) (by omega) _ (by omega) _ a.2.1 a.2.2.1 rfl)
    · have e : p + min 65535 (to_ - p) = to_ := by omega
      rw [ite_eq_right hmore, ite_eq_left e]
      have := stored_one_runs last data p (min 65535 (to_ - p)) to_ (by omega) (by omega) ht
        w hw hwn rest
      rwa [e, empty] at this

theorem block_runs (last : Bool) (data : ByteArray) (ts : Array Token) (from_ to_ : Nat)
    (hft : from_ ≤ to_) (ht : to_ ≤ data.size) (hv : Valid (data.extract 0 from_) ts.toList)
    (hexp : ts.toList.foldl expandToken (data.extract 0 from_) = data.extract 0 to_)
    (w : Writer) (hw : w.Ok) (hn : w.n < 8) (rest : List PngStep.Token) :
    Runs w (writeBlock w data ts from_ to_ last.toNat)
      (fun bits => ⟨.idle, ts.toList.map toTok ++ rest, [], done data from_, bits⟩)
      (fun bits => ⟨Mode.after last, rest, [], done data to_, bits⟩) := by
  have hlast : last.toNat < 2 ^ 1 := by cases last <;> decide
  have expands := expands_valid ts.toList _ hv
  rw [hexp, rev_extract, rev_extract] at expands
  have stored : Runs w (writeStored data last.toNat from_ to_ w)
      (fun bits => ⟨.idle, ts.toList.map toTok ++ rest, [], done data from_, bits⟩)
      (fun bits => ⟨Mode.after last, rest, [], done data to_, bits⟩) := by
    obtain ⟨l, a, r⟩ := writeStored_runs last data from_ to_ hft ht w hw hn rest
    refine ⟨l, a, fun bits hb => ?_⟩
    by_cases empty : ts.toList = []
    · rw [empty] at hexp ⊢
      have e : from_ = to_ := by
        have := congrArg ByteArray.size hexp
        simp only [List.foldl_nil, ByteArray.size_extract] at this
        omega
      have : slice data from_ to_ = [] := by simp [slice, e]
      have run := r bits hb
      rwa [this] at run
    · refine .head (.take (data := slice data from_ to_) (by simpa using empty) ?_) (r bits hb)
      rwa [done_slice data from_ to_ hft]
  unfold writeBlock
  dsimp only
  split
  · exact stored
  · split
    · rename_i hcond
      rw [Bool.and_eq_true] at hcond
      have hp := hcond.2
      rw [Bool.and_eq_true] at hp
      obtain ⟨hwt, _, hcl, hcd, h256, hc⟩ := plan_spec _ ts hp.1
      obtain ⟨tab, rl, rd⟩ := tables_spec _ ts hp.1 hp.2
      have a := put_writes hw last.toNat 1 hlast
      have b := a.trans (put_writes a.2.1 2 2 (by decide))
      have c := b.trans (hwt _ b.2.1 b.2.2.1)
      have d := c.trans (writeBody_writes hcl hcd h256 hv hc c.2.1 c.2.2.1)
      refine ⟨_, d, fun bits _ => ?_⟩
      have head := BStep.dynamic (ts := ts.toList.map toTok ++ rest) (hist := done data from_)
        (bits := bits) last tab (rfc_valid rl) (rfc_valid rd) (num_spec 1 _ hlast)
        (num_spec 2 2 (by decide))
      have body := body_runs rl rd h256 last ts.toList _ hv hc rest
        (bits ++ natBits last.toNat 1 ++ natBits 2 2 ++ tableBits (makePlan ts))
      rw [hexp, rev_extract, rev_extract] at body
      refine .head head ?_
      simpa only [List.append_assoc] using body
    · split
      · exact stored
      · have h256 : symOk fixedLitLengths 256 = true := symOk_fixedLit 256 (by simp)
        have hc := valid_fixed_coded ts.toList _ hv
        have a := put_writes hw last.toNat 1 hlast
        have b := a.trans (put_writes a.2.1 1 2 (by decide))
        have c := b.trans
          (writeBody_writes check_fixedLit check_fixedDist h256 hv hc b.2.1 b.2.2.1)
        refine ⟨_, c, fun bits _ => ?_⟩
        have head := BStep.fixed (ts := ts.toList.map toTok ++ rest) (hist := done data from_)
          (bits := bits) last (fixedLit_toList ▸ rfc_valid rfc_fixedLit)
          (fixedDist_toList ▸ rfc_valid rfc_fixedDist) (num_spec 1 _ hlast)
          (num_spec 2 1 (by decide))
        have body := body_runs rfc_fixedLit rfc_fixedDist h256 last ts.toList _ hv hc rest
          (bits ++ natBits last.toNat 1 ++ natBits 1 2)
        rw [hexp, rev_extract, rev_extract, fixedLit_toList, fixedDist_toList] at body
        refine .head head ?_
        simpa only [List.append_assoc] using body

theorem deflateBlocks_runs (data : ByteArray) (tokens : Array Token) (start from_ : Nat)
    (hf : from_ ≤ data.size)
    (hv : Valid (data.extract 0 from_) (tokens.toList.drop start))
    (hexp : (tokens.toList.drop start).foldl expandToken (data.extract 0 from_) = data)
    (w : Writer) (hw : w.Ok) (hn : w.n < 8) :
    Runs w (deflateBlocks data tokens start from_ w)
      (fun bits => ⟨.idle, (tokens.toList.drop start).map toTok, [], done data from_, bits⟩)
      (fun bits => ⟨.done, [], [], done data data.size, bits⟩) := by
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
    generalize hts : tokens.toList.drop start = ts at hv hexp hchunkList hrestList hto ⊢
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
    have toks : ts.map toTok
        = (ts.take blockTokens).map toTok ++ (ts.drop blockTokens).map toTok := by
      rw [← List.map_append, hsplit]
    rw [deflateBlocks]
    rw [hto]
    by_cases hlast : tokens.size ≤ start + blockTokens
    · rw [ite_eq_left hlast]
      have e : ts.drop blockTokens = [] := by
        rw [hrestList]; exact List.drop_eq_nil_of_le (by simpa using hlast)
      have hend : data.extract 0 (from_ + ((ts.take blockTokens).map tokenSize).sum) = data := by
        rw [← hchunk]; rw [e] at hexp'; exact hexp'
      have eq : from_ + ((ts.take blockTokens).map tokenSize).sum = data.size := by
        have := congrArg ByteArray.size hend
        rw [ByteArray.size_extract] at this
        omega
      have := block_runs true data (tokens.extract start (start + blockTokens)) from_
        (from_ + ((ts.take blockTokens).map tokenSize).sum) (by omega) hle
        (by rw [hchunkList]; exact hv'.1) (by rw [hchunkList]; exact hchunk) w hw hn []
      rw [hchunkList, eq] at this
      rw [eq, toks, e]
      exact this
    · rw [ite_eq_right hlast]
      have h1 := block_runs false data (tokens.extract start (start + blockTokens)) from_
        (from_ + ((ts.take blockTokens).map tokenSize).sum) (by omega) hle
        (by rw [hchunkList]; exact hv'.1) (by rw [hchunkList]; exact hchunk) w hw hn
        ((ts.drop blockTokens).map toTok)
      rw [hchunkList, ← toks] at h1
      obtain ⟨l, a, r⟩ := h1
      refine Runs.trans ⟨l, a, r⟩ ?_
      rw [hchunk, hrestList] at hv' hexp'
      rw [hrestList]
      exact ih (tokens.size - (start + blockTokens)) (by simp only [blockTokens] at hlast ⊢; omega)
        (start + blockTokens) _ hle hv'.2 hexp' _ a.2.1 a.2.2.1 rfl

/-- `compress` の結果は、LZ77 とブロックの遷移の列で作れる -/
theorem compress_runs (data : ByteArray) :
    ∃ tokens hist bits pad bytes,
      Star LStep ⟨data.data.toList, [], []⟩ ⟨[], hist, tokens⟩ ∧
      Star BStep ⟨.idle, tokens, [], [], []⟩ ⟨.done, [], [], done data data.size, bits⟩ ∧
      pad.length < 8 ∧ ByteBits bytes (bits ++ pad) ∧
      (compress data).data.toList
        = 0x78 :: 0x9c :: (bytes ++ (Hlang.Png.be (adler32 data)).data.toList) := by
  let w0 : Writer := { out := ByteArray.empty.push 0x78 |>.push 0x9c }
  have e0 : data.extract 0 0 = ByteArray.empty := by simp
  have lz := lz_runs (tokenize data).toList .empty (valid_tokenize data) []
  obtain ⟨s, hs, lrun⟩ := lz
  have es : s = data.data.toList := by
    rw [Array.foldl_toList] at hs
    have e : (tokenize data).foldl expandToken .empty = data := expand_tokenize data
    rw [e] at hs
    simpa using hs.symm
  subst es
  have h := deflateBlocks_runs data (tokenize data) 0 0 (Nat.zero_le _)
    (by rw [e0, List.drop_zero]; exact valid_tokenize data)
    (by rw [e0, List.drop_zero]; exact foldl_tokenize data) w0 (Nat.two_pow_pos 0)
    (show (0 : Nat) < 8 by decide)
  obtain ⟨l, a, run⟩ := h
  have hbits0 : w0.toBits = byteBits [0x78, 0x9c] := by rfl
  have h16 : w0.toBits.length = 16 := by rw [hbits0, length_byteBits]; rfl
  have blocks := run [] (by rw [h16]; rfl)
  rw [List.drop_zero, List.nil_append] at blocks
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
  refine ⟨_, _, l, natBits 0 ((8 - w'.n) % 8), tail, lrun, blocks,
    by rw [length_natBits]; omega, hbits ▸ byteBits_spec tail, ?_⟩
  rw [Hlang.Png.pushBe32_eq, ByteArray.data_append, Array.toList_append, hout]
  rfl

end Hlang.Zlib

namespace Hlang.Png

open Hlang.PngStep

/-- 実装の書き出しは、操作的意味論の実行の 1 つになっている -/
theorem encode_runs (img : Image) (file : ByteArray) (h : encode img = .ok file) :
    Encodes img.width img.height img.rgba.data.toList file.data.toList := by
  -- 形の仕様の証明から、行への分け方とフィルタの結果、枠の性質を取り出す
  obtain ⟨width, height, rgba⟩ := img
  unfold encode at h
  dsimp only at h ⊢
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · contradiction
  rename_i hdim
  split at h
  · contradiction
  rename_i hlen
  split at h
  · contradiction
  rename_i hbody
  injection h with h
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hdim
  obtain ⟨⟨hw0, hh0⟩, hmax⟩ := hdim
  have hrgba : rgba.size = width * height * 4 := by simpa using hlen
  have hmaxv : maxPixels = 2 ^ 26 := by decide
  have hwle : width ≤ width * height := Nat.le_mul_of_pos_right _ (by omega)
  have hhle : height ≤ width * height := Nat.le_mul_of_pos_left _ (by omega)
  have hsize : (0 + height) * (width * 4) = rgba.size := by
    rw [hrgba, Nat.zero_add, Nat.mul_comm, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm 4]
  generalize hraw : filterRows rgba (width * 4) 4 0 height
    (ByteArray.emptyWithCapacity ((width * 4 + 1) * height)) = raw at h hbody
  obtain ⟨tokens, hist, bits, pad, bytes, lrun, brun, hpad, hbytes, hz⟩ := Zlib.compress_runs raw
  have rawlist : raw.data.toList = (List.range' 0 height).flatMap (rowList rgba (width * 4) 4) := by
    rw [← hraw, filterRows_toList]
    simp [ByteArray.emptyWithCapacity]
    <;> rfl
  have scan := scanlines_spec rgba (width * 4) 0 height (by omega)
  rw [← rawlist] at scan
  obtain ⟨last, frun⟩ := scanlines_runs scan []
  rw [List.nil_append] at frun
  have rows := rows_spec rgba (width * 4) 0 height (by omega) hsize
  rw [Nat.zero_mul, List.drop_zero] at rows
  have ihdr : (Zlib.pushBe32 (Zlib.pushBe32 .empty width.toUInt32) height.toUInt32 |>.push 8
      |>.push 6 |>.push 0 |>.push 0 |>.push 0).data.toList
      = (be width.toUInt32).data.toList ++ (be height.toUInt32).data.toList ++ [8, 6, 0, 0, 0] := by
    simp [be, Zlib.pushBe32, ByteArray.data_push, ByteArray.empty, ByteArray.emptyWithCapacity]
    <;> rfl
  have hfile : file.data.toList = PngSpec.signature
      ++ (chunkBytes "IHDR" (Zlib.pushBe32 (Zlib.pushBe32 .empty width.toUInt32) height.toUInt32
            |>.push 8 |>.push 6 |>.push 0 |>.push 0 |>.push 0)).data.toList
      ++ (chunkBytes "IDAT" (Zlib.compress raw)).data.toList
      ++ (chunkBytes "IEND" .empty).data.toList := by
    rw [← h, chunk_eq, chunk_eq, chunk_eq]
    have sig : Png.signature.data.toList = PngSpec.signature := rfl
    simp only [ByteArray.data_append, Array.toList_append, sig]
  have tIHDR : "IHDR".toUTF8.data.toList = PngSpec.IHDR := by decide
  have tIDAT : "IDAT".toUTF8.data.toList = PngSpec.IDAT := by decide
  have tIEND : "IEND".toUTF8.data.toList = PngSpec.IEND := by decide
  have hw : width.toUInt32.toNat = width := by simp [Nat.toUInt32]; omega
  have hh : height.toUInt32.toNat = height := by simp [Nat.toUInt32]; omega
  have c1 := chunk_spec "IHDR" (Zlib.pushBe32 (Zlib.pushBe32 .empty width.toUInt32)
    height.toUInt32 |>.push 8 |>.push 6 |>.push 0 |>.push 0 |>.push 0)
    (by simp [Zlib.pushBe32, ByteArray.size_push])
  rw [tIHDR, ihdr] at c1
  have c2 := chunk_spec "IDAT" (Zlib.compress raw) (by omega)
  rw [tIDAT, hz] at c2
  have c3 := chunk_spec "IEND" .empty (by decide)
  rw [tIEND] at c3
  rw [hfile]
  exact .mk (by omega) (by omega) (by omega) (by simpa using hrgba) rows frun lrun brun hpad hbytes
    (Zlib.adler32_spec raw) (be_spec _)
    (by have := be_spec width.toUInt32; rwa [hw] at this)
    (by have := be_spec height.toUInt32; rwa [hh] at this) c1 c2 c3

end Hlang.Png
