import Hlang.Asm

/-!
Z80 逆アセンブラ。OCaml 版 hlang の `src/dis.ml`（コミット 928ed3e）の移植。
エミュレータと同じ x y z p q の読み方で、`Asm` の命令データに戻す。
アセンブラの逆関数なので、「逆アセンブルして組み立て直すと元に戻る」ことで両方を検査できる。
-/

namespace Hlang.Dis

open Hlang.Asm

def sx (v : Nat) : Int64 := Int64.ofNat v - (if v > 127 then 256 else 0)

/-- 「次の 1 バイトを読んで、値ごとに続きを選ぶ」木。読み取りを関数にせず木にしておくと、
すべてのバイトの組み合わせを調べ尽くせる（`DisProofs`） -/
inductive P (α : Type) where
  | ret (a : α)
  | fail                                            -- 公式の命令ではない
  | read (k : UInt8 → P α)

def P.bind {α β : Type} : P α → (α → P β) → P β
  | .ret a, f => f a
  | .fail, _ => .fail
  | .read k, f => .read fun b => (k b).bind f

instance : Monad P where
  pure := .ret
  bind := P.bind

/-- 番地 `pc` から読んで木をたどる。戻り値は結果と読んだバイト数 -/
def P.run {α : Type} (rd : Nat → Option UInt8) : P α → Nat → Option (α × Nat)
  | .ret a, _ => some (a, 0)
  | .fail, _ => none
  | .read k, pc =>
    match rd pc with
    | none => none
    | some b => (P.run rd (k b) (pc + 1)).map fun p => (p.1, p.2 + 1)

/-- 読み取りの状態。`ix` は前置された IX/IY、`used` はそれが効いたか -/
structure St where
  ix : Option String := none
  used : Bool := false

abbrev D := StateT St P

def no {α} : D α := fun _ => .fail

def next : D Nat := fun s => .read fun b => .ret (b.toNat, s)

def hl : D Arg := do
  match (← get).ix with
  | none => return .r "hl"
  | some r => modify ({ · with used := true }); return .r r

/-- `(HL)` か `(IX+d)` -/
def mem : D Arg := do
  match (← get).ix with
  | none => return .mem (.r "hl")
  | some r =>
    modify ({ · with used := true })
    return .mem (.idx r (.num (sx (← next))))

def imm (n : Nat) : Arg := .imm (.num (Int64.ofNat n))
def n8 : D Arg := return imm (← next)
def nn : D Arg := do
  let l ← next
  return imm (l + 256 * (← next))
/-- 相対ジャンプの行き先は、ここでは距離のまま。`dis` が番地に直す -/
def rel : D Arg := return .imm (.num (sx (← next)))

def r8 (i : Nat) : D Arg :=
  if i = 6 then mem else return .r (#["b", "c", "d", "e", "h", "l", "", "a"][i]!)
def rp (p : Nat) : D Arg :=
  if p = 2 then hl else return .r (#["bc", "de", "", "sp"][p]!)
def rp2 (p : Nat) : D Arg := if p = 3 then return .r "af" else rp p
def cc (y : Nat) : Arg := .r (#["nz", "z", "nc", "c", "po", "pe", "p", "m"][y]!)

def aluNames : Array String := #["add", "adc", "sub", "sbc", "and", "xor", "or", "cp"]
def rotNames : Array String := #["rlc", "rrc", "rl", "rr", "sla", "sra", "sll", "srl"]

/-- Zilog の書き方: `add a,x` `adc a,x` `sbc a,x` だが `sub x` `and x` … -/
def aluIns (y : Nat) (x : Arg) : Line :=
  .ins aluNames[y]! (if y < 4 && y != 2 then [.r "a", x] else [x])

/-- オペランドのない命令を、バイト列から引く -/
def plainName (bytes : List Int64) : D Line := do
  let names := ["nop", "rlca", "rrca", "rla", "rra", "daa", "cpl", "scf", "ccf", "halt", "ret", "exx",
    "di", "ei", "neg", "retn", "reti", "rrd", "rld", "ldi", "cpi", "ini", "outi", "ldd", "cpd", "ind",
    "outd", "ldir", "cpir", "inir", "otir", "lddr", "cpdr", "indr", "otdr"]
  let some name := names.find? (plain · == some bytes) | no
  return .ins name []

def cb : D Line := do
  let m ← if (← get).ix.isSome then some <$> mem else pure none   -- d は命令コードより前
  let op ← next
  let x := op >>> 6; let y := (op >>> 3) &&& 7; let z := op &&& 7
  let a ← match m with
    | some a => if z != 6 then no else pure a
    | none => r8 z
  if x = 0 then
    if y = 6 then no                           -- sll は非公式
    return .ins rotNames[y]! [a]
  else return .ins (#["", "bit", "res", "set"][x]!) [imm y, a]

def ed : D Line := do
  if (← get).ix.isSome then no
  let op ← next
  let x := op >>> 6; let y := (op >>> 3) &&& 7; let z := op &&& 7
  let p := y >>> 1; let q := y &&& 1
  let other := plainName [0xed, Int64.ofNat op]
  match x, z with
  | 1, 0 => if y != 6 then return .ins "in" [← r8 y, .mem (.r "c")] else other
  | 1, 1 => if y != 6 then return .ins "out" [.mem (.r "c"), ← r8 y] else other
  | 1, 2 => return .ins (if q = 0 then "sbc" else "adc") [.r "hl", ← rp p]
  | 1, 3 =>
    if p = 2 then other
    else
      let a := Arg.mem (← nn)
      let r ← rp p
      return .ins "ld" (if q = 0 then [a, r] else [r, a])
  | 1, 6 => if y = 0 || y = 2 || y = 3 then return .ins "im" [imm (y - 1)] else other
  | 3, 1 => if y < 4 then return .ins "mulub" [.r "a", ← r8 y] else other       -- R800
  | 3, 3 =>                                                                        -- R800
    if q = 0 && (p = 0 || p = 3) then return .ins "muluw" [.r "hl", ← rp p] else other
  | 1, 7 =>
    match y with
    | 0 => return .ins "ld" [.r "i", .r "a"]
    | 1 => return .ins "ld" [.r "r", .r "a"]
    | 2 => return .ins "ld" [.r "a", .r "i"]
    | 3 => return .ins "ld" [.r "a", .r "r"]
    | _ => other
  | _, _ => other

/-- IX/IY の前置を読んだあとの、命令コード `op` から先。`dd` `fd` `ed` は含まない -/
def body (op : Nat) : D Line := do
  let x := op >>> 6; let y := (op >>> 3) &&& 7; let z := op &&& 7
  let p := y >>> 1; let q := y &&& 1
  let other := plainName [Int64.ofNat op]
  match x, z with
  | 0, 0 =>
    match y with
    | 0 => other
    | 1 => return .ins "ex" [.r "af", .r "af'"]
    | 2 => return .ins "djnz" [← rel]
    | 3 => return .ins "jr" [← rel]
    | _ => return .ins "jr" [cc (y - 4), ← rel]
  | 0, 1 =>
    if q = 0 then
      let r ← rp p
      return .ins "ld" [r, ← nn]
    else
      let h ← hl
      return .ins "add" [h, ← rp p]
  | 0, 2 =>
    if p < 2 then
      let m := Arg.mem (.r (if p = 0 then "bc" else "de"))
      return .ins "ld" (if q = 0 then [m, .r "a"] else [.r "a", m])
    else
      let m := Arg.mem (← nn)
      let r ← if p = 2 then hl else pure (.r "a")
      return .ins "ld" (if q = 0 then [m, r] else [r, m])
  | 0, 3 => return .ins (if q = 0 then "inc" else "dec") [← rp p]
  | 0, 4 => return .ins "inc" [← r8 y]
  | 0, 5 => return .ins "dec" [← r8 y]
  | 0, 6 =>
    let r ← r8 y
    return .ins "ld" [r, ← n8]
  | 1, _ =>
    if op = 0x76 then other
    else if y = 6 || z = 6 then
      -- (IX+d) を使うとき、相手の H, L はそのまま
      let m ← mem
      modify ({ · with ix := none })
      let r ← r8 (if y = 6 then z else y)
      return .ins "ld" (if y = 6 then [m, r] else [r, m])
    else return .ins "ld" [← r8 y, ← r8 z]
  | 2, _ => return aluIns y (← r8 z)
  | 3, 0 => return .ins "ret" [cc y]
  | 3, 1 =>
    if q = 0 then return .ins "pop" [← rp2 p]
    else if p = 2 then return .ins "jp" [.mem (← hl)]
    else if p = 3 then return .ins "ld" [.r "sp", ← hl]
    else other
  | 3, 2 => return .ins "jp" [cc y, ← nn]
  | 3, 3 =>
    match y with
    | 0 => return .ins "jp" [← nn]
    | 1 => cb
    | 2 => return .ins "out" [.mem (← n8), .r "a"]
    | 3 => return .ins "in" [.r "a", .mem (← n8)]
    | 4 => return .ins "ex" [.mem (.r "sp"), ← hl]
    | 5 => return .ins "ex" [.r "de", .r "hl"]
    | _ => other
  | 3, 4 => return .ins "call" [cc y, ← nn]
  | 3, 5 =>
    if q = 0 then return .ins "push" [← rp2 p]
    else if p = 0 then return .ins "call" [← nn]
    else no
  | 3, 6 => return aluIns y (← n8)
  | 3, 7 => return .ins "rst" [imm (y * 8)]
  | _, _ => other

/-- 1 命令を読む。前置は 1 つまで -/
def instruction : D Line := do
  let op ← next
  if op = 0xed then ed
  else if op = 0xdd || op = 0xfd then
    modify ({ · with ix := some (if op = 0xdd then "ix" else "iy") })
    let op ← next
    if op = 0xdd || op = 0xfd || op = 0xed then no
    let line ← body op
    if !(← get).used then no                   -- 前置が効かない命令
    return line
  else body op

/-- 相対ジャンプか -/
def relative (op : String) : Bool := op == "jr" || op == "djnz"

/-- 相対ジャンプの行き先の数に `f` をかける -/
def relocate (f : Int64 → Int64) : Line → Line
  | .ins op args =>
    .ins op (if relative op then args.map fun
      | .imm (.num d) => .imm (.num (f d))
      | a => a
      else args)
  | l => l

/-- `rd` は番地 → バイト（読めなければ `none`）。戻り値は (1 行, 長さ)。命令にできなければ `db` -/
def dis (rd : Nat → Option UInt8) (pc : Nat) : Line × Nat :=
  match (instruction.run {}).run rd pc with
  | some ((line, _), len) => (relocate (fun d => (Int64.ofNat (pc + len) + d) &&& 0xffff) line, len)
  | none => (.db [.num (Int64.ofNat ((rd pc).map (·.toNat) |>.getD 0))], 1)

/-! ## 実行を速くする

1 バイト目ごとの木を、先に 256 個作っておく。オペランドのない命令は、読むだけで済む。
`dis` と等しいことを証明して `@[csimp]` で差し替えるので、`dis` についての定理はそのまま使える。 -/

/-- 1 バイト目が `b` のときの続きの木 -/
def afterFirst (b : UInt8) : P (Line × St) :=
  match instruction.run {} with
  | .read k => k b
  | t => t

def firstByte : Array (P (Line × St)) := Array.ofFn (n := 256) fun i => afterFirst (UInt8.ofNat i.val)

def disFast (rd : Nat → Option UInt8) (pc : Nat) : Line × Nat :=
  let found : Option ((Line × St) × Nat) := match rd pc with
    | none => none
    | some b => ((firstByte.getD b.toNat .fail).run rd (pc + 1)).map fun p => (p.1, p.2 + 1)
  match found with
  | some ((line, _), len) => (relocate (fun d => (Int64.ofNat (pc + len) + d) &&& 0xffff) line, len)
  | none => (.db [.num (Int64.ofNat ((rd pc).map (·.toNat) |>.getD 0))], 1)

@[csimp] theorem dis_eq_disFast : @dis = @disFast := by
  funext rd pc
  have h : (instruction.run {}).run rd pc = (match rd pc with
      | none => none
      | some b => ((firstByte.getD b.toNat .fail).run rd (pc + 1)).map fun p => (p.1, p.2 + 1)) := by
    have t : instruction.run {} = .read afterFirst := rfl
    rw [t, P.run]
    cases rd pc with
    | none => rfl
    | some b =>
      have e : firstByte.getD b.toNat .fail = afterFirst b := by
        have hb : b.toNat < firstByte.size := by
          simp only [firstByte, Array.size_ofFn]; exact b.toNat_lt
        rw [Array.getD, dite_eq_left hb]
        simp [firstByte]
      simp only [e]
  unfold dis disFast
  rw [h]

/-! ## 一覧 -/

def digits (width n : Nat) : String :=
  let s := Nat.toDigits 16 n
  String.ofList (List.replicate (width - s.length) '0' ++ s)

def padRight (width : Nat) (s : String) : String :=
  s ++ String.ofList (List.replicate (width - s.length) ' ')

def reader (bin : ByteArray) (org : Nat) : Nat → Option UInt8 :=
  fun a => if a < org then none else bin[a - org]?

def hexBytes (rd : Nat → Option UInt8) (pc len : Nat) : String :=
  " ".intercalate <| (List.range' pc len).map fun a => digits 2 ((rd a).map (·.toNat) |>.getD 0)

/-- 番地 `pc` の 1 行と、その長さ。`data` の範囲 [始め, 終わり) は命令にせず 8 バイトずつ `db` にする -/
def item (bin : ByteArray) (org : Nat) (data : List (Nat × Nat)) (pc : Nat) : Line × Nat :=
  let ends := org + bin.size
  let rd := reader bin org
  let byte (a : Nat) : Expr := .num (Int64.ofNat ((rd a).map (·.toNat) |>.getD 0))
  let inData (a : Nat) : Bool := data.any fun (lo, hi) => a >= lo && a < hi
  if inData pc then
    let hi := data.foldl (fun m (lo, hi) => if pc >= lo && pc < hi then hi else m) pc
    let k := max 1 (min 8 (min hi ends - pc))
    (.db ((List.range' pc k).map byte), k)
  else
    match dis rd pc with
    | (.ins op args, len) =>
      if (List.range' (pc + 1) (len - 1)).any inData then (.db [byte pc], 1) else (.ins op args, len)
    | _ => (.db [byte pc], 1)

/-- バイナリ全体を、(番地, 行, 長さ) の列にする -/
def items (bin : ByteArray) (org : Nat) (data : List (Nat × Nat)) (pc : Nat) :
    List (Nat × Line × Nat) :=
  if pc < org + bin.size then
    let it := item bin org data pc
    (pc, it.1, it.2) :: items bin org data (pc + max 1 it.2)
  else []
termination_by org + bin.size - pc

/-- 番地・バイト列・命令を並べた一覧 -/
def listing (bin : ByteArray) (org : Nat := 0) : String := Id.run do
  let rd := reader bin org
  let mut out := ""
  let mut pc := org
  while pc < org + bin.size do
    let (line, len) := dis rd pc
    out := out ++ s!"{digits 4 pc}  {padRight 12 (hexBytes rd pc len)}{showLine false line}\n"
    pc := pc + max 1 len
  return out

/-! ## ZMA 形式にする。組み立て直せる形で、コメントに番地と機械語を付ける -/

/-- image の外を呼ぶ・飛ぶときの名前（MSX の BIOS） -/
def bios : List (Int64 × String) :=
  [(0x47, "wrtvdp"), (0x4a, "rdvrm"), (0x4d, "wrtvrm"), (0x56, "filvrm"), (0x5c, "ldirvm"),
   (0x5f, "chgmod"), (0x62, "chgclr"), (0x90, "gicini"), (0x93, "wrtpsg"), (0x96, "rdpsg"),
   (0xa2, "chput"), (0xc6, "posit"), (0xd5, "gtstck"), (0xd8, "gttrig"), (0x141, "snsmat")]

/-- ポートの名前 -/
def ports : List (Int64 × String) :=
  [(0x98, "MSX VDP data"), (0x99, "MSX VDP ctrl"), (0xa0, "MSX PSG addr"), (0xa1, "MSX PSG data"),
   (0xa8, "MSX slot"), (0xbe, "SMS VDP data"), (0xbf, "SMS VDP ctrl"), (0x7f, "SMS PSG"),
   (0xdc, "SMS pad 1")]

def label (t : Nat) : String := "L" ++ digits 4 t

/-- 飛び先がこの中の行の先頭なら、その番地 -/
def target (starts : Std.HashMap Nat Unit) (org ends : Nat) : Line → Option Nat
  | .ins op args =>
    if ["jp", "jr", "call", "djnz"].contains op then
      match args.getLast? with
      | some (.imm (.num t)) =>
        let t := t.toNatClampNeg
        if t >= org && t < ends && starts.contains t then some t else none
      | _ => none
    else none
  | _ => none

/-- 飛び先の数をラベルに置き換えた行。(番地, 長さ, ラベルを付けるか, 行) -/
def labelledItems (bin : ByteArray) (org : Nat) (data : List (Nat × Nat)) :
    List (Nat × Nat × Bool × Line) :=
  let ends := org + bin.size
  let code := items bin org data org
  let starts : Std.HashMap Nat Unit := code.foldl (fun m (pc, _, _) => m.insert pc ()) {}
  let labelled : Std.HashMap Nat Unit := code.foldl (init := {}) fun m (_, l, _) =>
    match target starts org ends l with
    | some t => m.insert t ()
    | none => m
  code.map fun (pc, line, len) =>
    let shown := match line, target starts org ends line with
      | .ins op args, some t => .ins op (args.dropLast ++ [.imm (.sym (label t))])
      | l, _ => l
    (pc, len, labelled.contains pc, shown)

/-- ZMA 出力のうち、組み立てに使う行（ラベルと命令） -/
def zmaLines (bin : ByteArray) (org : Nat := 0) (data : List (Nat × Nat) := []) : List Line :=
  (labelledItems bin org data).flatMap fun (pc, _, labelled, line) =>
    if labelled then [.label (label pc), line] else [line]

/-- `data`: 命令にせず `db` にする範囲 [始め, 終わり)。データの表を命令として読まないために使う -/
def zma (bin : ByteArray) (org : Nat := 0) (data : List (Nat × Nat) := []) : String := Id.run do
  let ends := org + bin.size
  let rd := reader bin org
  let mut out := s!"; ZMA 形式（HRA! さんの zma で組み立て直せる書き方）の逆アセンブル（{bin.size} バイト、番地 0x{digits 4 org}〜0x{digits 4 (ends - 1)}）。\n; 行末のコメントは「番地: 機械語」。L で始まる名前は、飛び先から付けたラベル。\n    org 0x{String.ofList (Nat.toDigits 16 org)}\n"
  for (pc, len, labelled, shown) in labelledItems bin org data do
    if labelled then out := out ++ label pc ++ ":\n"
    let hint : Option String := match shown with
      | .ins op [.imm (.num t)] =>
        if op == "call" || op == "jp" then (bios.lookup t).map ("BIOS " ++ ·) else none
      | .ins op args =>
        if op == "in" || op == "out" then
          args.findSome? fun
            | .mem (.imm (.num p)) => ports.lookup p
            | _ => none
        else none
      | _ => none
    let hint := match hint with | some h => "  " ++ h | none => ""
    -- 桁は OCaml 版と同じく UTF-8 のバイト数で揃える（中身は ASCII）
    out := out ++ s!"{padRight 32 (showLine true shown)}; {digits 4 pc}: {hexBytes rd pc len}{hint}\n"
  return out

end Hlang.Dis
