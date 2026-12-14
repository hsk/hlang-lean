import Hlang.Asm

/-!
Z80 逆アセンブラ。OCaml 版 hlang の `src/dis.ml`（コミット 928ed3e）の移植。
エミュレータと同じ x y z p q の読み方で、`Asm` の命令データに戻す。
アセンブラの逆関数なので、「逆アセンブルして組み立て直すと元に戻る」ことで両方を検査できる。
-/

namespace Hlang.Dis

open Hlang.Asm

private def sx (v : Nat) : Int64 := Int64.ofNat v - (if v > 127 then 256 else 0)

/-- 読み取りの状態。`ix` は前置された IX/IY、`used` はそれが効いたか -/
private structure St where
  at_ : Nat
  ix : Option String := none
  used : Bool := false

/-- 失敗は「公式の命令ではない」か「バイトが足りない」 -/
private abbrev D (rd : Nat → Option UInt8) := let _ := rd; StateT St Option

variable (rd : Nat → Option UInt8)

private def next : D rd Nat := do
  let some b := rd (← get).at_ | failure
  modify fun s => { s with at_ := s.at_ + 1 }
  return b.toNat

private def hl : D rd Arg := do
  match (← get).ix with
  | none => return .r "hl"
  | some r => modify ({ · with used := true }); return .r r

/-- `(HL)` か `(IX+d)` -/
private def mem : D rd Arg := do
  match (← get).ix with
  | none => return .mem (.r "hl")
  | some r =>
    modify ({ · with used := true })
    return .mem (.idx r (.num (sx (← next rd))))

private def imm (n : Nat) : Arg := .imm (.num (Int64.ofNat n))
private def n8 : D rd Arg := return imm (← next rd)
private def nn : D rd Arg := do
  let l ← next rd
  return imm (l + 256 * (← next rd))
private def rel : D rd Arg := do
  let d := sx (← next rd)
  return .imm (.num ((Int64.ofNat (← get).at_ + d) &&& 0xffff))

private def r8 (i : Nat) : D rd Arg :=
  if i = 6 then mem rd else return .r (#["b", "c", "d", "e", "h", "l", "", "a"][i]!)
private def rp (p : Nat) : D rd Arg :=
  if p = 2 then hl rd else return .r (#["bc", "de", "", "sp"][p]!)
private def rp2 (p : Nat) : D rd Arg := if p = 3 then return .r "af" else rp rd p
private def cc (y : Nat) : Arg := .r (#["nz", "z", "nc", "c", "po", "pe", "p", "m"][y]!)

private def aluNames : Array String := #["add", "adc", "sub", "sbc", "and", "xor", "or", "cp"]
private def rotNames : Array String := #["rlc", "rrc", "rl", "rr", "sla", "sra", "sll", "srl"]

/-- Zilog の書き方: `add a,x` `adc a,x` `sbc a,x` だが `sub x` `and x` … -/
private def aluIns (y : Nat) (x : Arg) : Line :=
  .ins aluNames[y]! (if y < 4 && y != 2 then [.r "a", x] else [x])

/-- オペランドのない命令を、バイト列から引く -/
private def plainName (bytes : List Int64) : D rd Line := do
  let names := ["nop", "rlca", "rrca", "rla", "rra", "daa", "cpl", "scf", "ccf", "halt", "ret", "exx",
    "di", "ei", "neg", "retn", "reti", "rrd", "rld", "ldi", "cpi", "ini", "outi", "ldd", "cpd", "ind",
    "outd", "ldir", "cpir", "inir", "otir", "lddr", "cpdr", "indr", "otdr"]
  let some name := names.find? (plain · == some bytes) | failure
  return .ins name []

private def cb : D rd Line := do
  let m ← if (← get).ix.isSome then some <$> mem rd else pure none   -- d は命令コードより前
  let op ← next rd
  let x := op >>> 6; let y := (op >>> 3) &&& 7; let z := op &&& 7
  let a ← match m with
    | some a => if z != 6 then failure else pure a
    | none => r8 rd z
  if x = 0 then
    if y = 6 then failure                           -- sll は非公式
    return .ins rotNames[y]! [a]
  else return .ins (#["", "bit", "res", "set"][x]!) [imm y, a]

private def ed : D rd Line := do
  if (← get).ix.isSome then failure
  let op ← next rd
  let x := op >>> 6; let y := (op >>> 3) &&& 7; let z := op &&& 7
  let p := y >>> 1; let q := y &&& 1
  let other := plainName rd [0xed, Int64.ofNat op]
  match x, z with
  | 1, 0 => if y != 6 then return .ins "in" [← r8 rd y, .mem (.r "c")] else other
  | 1, 1 => if y != 6 then return .ins "out" [.mem (.r "c"), ← r8 rd y] else other
  | 1, 2 => return .ins (if q = 0 then "sbc" else "adc") [.r "hl", ← rp rd p]
  | 1, 3 =>
    if p = 2 then other
    else
      let a := Arg.mem (← nn rd)
      let r ← rp rd p
      return .ins "ld" (if q = 0 then [a, r] else [r, a])
  | 1, 6 => if y = 0 || y = 2 || y = 3 then return .ins "im" [imm (y - 1)] else other
  | 3, 1 => if y < 4 then return .ins "mulub" [.r "a", ← r8 rd y] else other       -- R800
  | 3, 3 =>                                                                        -- R800
    if q = 0 && (p = 0 || p = 3) then return .ins "muluw" [.r "hl", ← rp rd p] else other
  | 1, 7 =>
    match y with
    | 0 => return .ins "ld" [.r "i", .r "a"]
    | 1 => return .ins "ld" [.r "r", .r "a"]
    | 2 => return .ins "ld" [.r "a", .r "i"]
    | 3 => return .ins "ld" [.r "a", .r "r"]
    | _ => other
  | _, _ => other

/-- IX/IY の前置を読んだあとの、命令コード `op` から先。`dd` `fd` `ed` は含まない -/
private def body (op : Nat) : D rd Line := do
  let x := op >>> 6; let y := (op >>> 3) &&& 7; let z := op &&& 7
  let p := y >>> 1; let q := y &&& 1
  let other := plainName rd [Int64.ofNat op]
  match x, z with
  | 0, 0 =>
    match y with
    | 0 => other
    | 1 => return .ins "ex" [.r "af", .r "af'"]
    | 2 => return .ins "djnz" [← rel rd]
    | 3 => return .ins "jr" [← rel rd]
    | _ => return .ins "jr" [cc (y - 4), ← rel rd]
  | 0, 1 =>
    if q = 0 then
      let r ← rp rd p
      return .ins "ld" [r, ← nn rd]
    else
      let h ← hl rd
      return .ins "add" [h, ← rp rd p]
  | 0, 2 =>
    if p < 2 then
      let m := Arg.mem (.r (if p = 0 then "bc" else "de"))
      return .ins "ld" (if q = 0 then [m, .r "a"] else [.r "a", m])
    else
      let m := Arg.mem (← nn rd)
      let r ← if p = 2 then hl rd else pure (.r "a")
      return .ins "ld" (if q = 0 then [m, r] else [r, m])
  | 0, 3 => return .ins (if q = 0 then "inc" else "dec") [← rp rd p]
  | 0, 4 => return .ins "inc" [← r8 rd y]
  | 0, 5 => return .ins "dec" [← r8 rd y]
  | 0, 6 =>
    let r ← r8 rd y
    return .ins "ld" [r, ← n8 rd]
  | 1, _ =>
    if op = 0x76 then other
    else if y = 6 || z = 6 then
      -- (IX+d) を使うとき、相手の H, L はそのまま
      let m ← mem rd
      modify ({ · with ix := none })
      let r ← r8 rd (if y = 6 then z else y)
      return .ins "ld" (if y = 6 then [m, r] else [r, m])
    else return .ins "ld" [← r8 rd y, ← r8 rd z]
  | 2, _ => return aluIns y (← r8 rd z)
  | 3, 0 => return .ins "ret" [cc y]
  | 3, 1 =>
    if q = 0 then return .ins "pop" [← rp2 rd p]
    else if p = 2 then return .ins "jp" [.mem (← hl rd)]
    else if p = 3 then return .ins "ld" [.r "sp", ← hl rd]
    else other
  | 3, 2 => return .ins "jp" [cc y, ← nn rd]
  | 3, 3 =>
    match y with
    | 0 => return .ins "jp" [← nn rd]
    | 1 => cb rd
    | 2 => return .ins "out" [.mem (← n8 rd), .r "a"]
    | 3 => return .ins "in" [.r "a", .mem (← n8 rd)]
    | 4 => return .ins "ex" [.mem (.r "sp"), ← hl rd]
    | 5 => return .ins "ex" [.r "de", .r "hl"]
    | _ => other
  | 3, 4 => return .ins "call" [cc y, ← nn rd]
  | 3, 5 =>
    if q = 0 then return .ins "push" [← rp2 rd p]
    else if p = 0 then return .ins "call" [← nn rd]
    else failure
  | 3, 6 => return aluIns y (← n8 rd)
  | 3, 7 => return .ins "rst" [imm (y * 8)]
  | _, _ => other

/-- 1 命令を読む。前置は 1 つまで -/
private def instruction : D rd Line := do
  let op ← next rd
  if op = 0xed then ed rd
  else if op = 0xdd || op = 0xfd then
    modify ({ · with ix := some (if op = 0xdd then "ix" else "iy") })
    let op ← next rd
    if op = 0xdd || op = 0xfd || op = 0xed then failure
    let line ← body rd op
    if !(← get).used then failure                   -- 前置が効かない命令
    return line
  else body rd op

/-- `rd` は番地 → バイト（読めなければ `none`）。戻り値は (1 行, 長さ)。命令にできなければ `db` -/
def dis (pc : Nat) : Line × Nat :=
  match (instruction rd).run { at_ := pc } with
  | some (line, s) => (line, s.at_ - pc)
  | none => (.db [.num (Int64.ofNat ((rd pc).map (·.toNat) |>.getD 0))], 1)

/-! ## 一覧 -/

private def digits (width n : Nat) : String :=
  let s := Nat.toDigits 16 n
  String.ofList (List.replicate (width - s.length) '0' ++ s)

private def padRight (width : Nat) (s : String) : String :=
  s ++ String.ofList (List.replicate (width - s.length) ' ')

private def reader (bin : ByteArray) (org : Nat) : Nat → Option UInt8 :=
  fun a => if a < org then none else bin[a - org]?

private def hexBytes (rd : Nat → Option UInt8) (pc len : Nat) : String :=
  " ".intercalate <| (List.range' pc len).map fun a => digits 2 ((rd a).map (·.toNat) |>.getD 0)

/-- 番地・バイト列・命令を並べた一覧 -/
def listing (bin : ByteArray) (org : Nat := 0) : String := Id.run do
  let rd := reader bin org
  let mut out := ""
  let mut pc := org
  while pc < org + bin.size do
    let (line, len) := dis rd pc
    out := out ++ s!"{digits 4 pc}  {padRight 12 (hexBytes rd pc len)}{showLine false line}\n"
    pc := pc + len
  return out

/-! ## ZMA 形式にする。組み立て直せる形で、コメントに番地と機械語を付ける -/

/-- image の外を呼ぶ・飛ぶときの名前（MSX の BIOS） -/
private def bios : List (Int64 × String) :=
  [(0x47, "wrtvdp"), (0x4a, "rdvrm"), (0x4d, "wrtvrm"), (0x56, "filvrm"), (0x5c, "ldirvm"),
   (0x5f, "chgmod"), (0x62, "chgclr"), (0x90, "gicini"), (0x93, "wrtpsg"), (0x96, "rdpsg"),
   (0xa2, "chput"), (0xc6, "posit"), (0xd5, "gtstck"), (0xd8, "gttrig"), (0x141, "snsmat")]

/-- ポートの名前 -/
private def ports : List (Int64 × String) :=
  [(0x98, "MSX VDP data"), (0x99, "MSX VDP ctrl"), (0xa0, "MSX PSG addr"), (0xa1, "MSX PSG data"),
   (0xa8, "MSX slot"), (0xbe, "SMS VDP data"), (0xbf, "SMS VDP ctrl"), (0x7f, "SMS PSG"),
   (0xdc, "SMS pad 1")]

private def label (t : Nat) : String := "L" ++ digits 4 t

/-- `data`: 命令にせず `db` にする範囲 [始め, 終わり)。データの表を命令として読まないために使う -/
def zma (bin : ByteArray) (org : Nat := 0) (data : List (Nat × Nat) := []) : String := Id.run do
  let ends := org + bin.size
  let rd := reader bin org
  let byte (a : Nat) : Expr := .num (Int64.ofNat ((rd a).map (·.toNat) |>.getD 0))
  let inData (a : Nat) : Bool := data.any fun (lo, hi) => a >= lo && a < hi
  let mut code : Array (Nat × Line × Nat) := #[]
  let mut here := org
  while here < ends do
    let pc := here
    let mut item : Line × Nat := (.db [byte pc], 1)
    if inData pc then                                -- 範囲の中は 8 バイトずつ db
      let hi := data.foldl (fun m (lo, hi) => if pc >= lo && pc < hi then hi else m) pc
      let k := min 8 (min hi ends - pc)
      item := (.db ((List.range' pc k).map byte), k)
    else
      match dis rd pc with
      | (.ins op args, len) =>
        if !(List.range' (pc + 1) (len - 1)).any inData then item := (.ins op args, len)
      | _ => pure ()
    code := code.push (pc, item.1, item.2)
    here := pc + max 1 item.2
  let starts : Std.HashMap Nat Unit := code.foldl (fun m (pc, _, _) => m.insert pc ()) {}
  let target : Line → Option Nat
    | .ins op args =>
      if ["jp", "jr", "call", "djnz"].contains op then
        match args.getLast? with
        | some (.imm (.num t)) =>
          let t := t.toNatClampNeg
          if t >= org && t < ends && starts.contains t then some t else none
        | _ => none
      else none
    | _ => none
  let labelled : Std.HashMap Nat Unit := code.foldl (init := {}) fun m (_, l, _) =>
    match target l with
    | some t => m.insert t ()
    | none => m
  let mut out := s!"; ZMA 形式（HRA! さんの zma で組み立て直せる書き方）の逆アセンブル（{bin.size} バイト、番地 0x{digits 4 org}〜0x{digits 4 (ends - 1)}）。\n; 行末のコメントは「番地: 機械語」。L で始まる名前は、飛び先から付けたラベル。\n    org 0x{String.ofList (Nat.toDigits 16 org)}\n"
  for (pc, line, len) in code do
    if labelled.contains pc then out := out ++ label pc ++ ":\n"
    let shown := match line, target line with
      | .ins op args, some t => .ins op (args.dropLast ++ [.imm (.sym (label t))])
      | l, _ => l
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
