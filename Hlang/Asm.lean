import Std.Data.HashMap

/-!
Z80 アセンブラ。OCaml 版 hlang の `src/asm.ml` の移植。
性能を比べるため、データの持ち方（命令名もレジスタ名も文字列）と手順は変えていない。
コンパイラ専用の表（`prims`、`writes`）はまだ移していない。
-/

namespace Hlang.Asm

/-- アセンブル時に決まる式 -/
inductive Expr where
  | num (n : Int64)
  | sym (s : String)                    -- ラベルの番地
  | add (a b : Expr)
  | lo (a : Expr)
  | hi (a : Expr)
  | bop (o : String) (a b : Expr)       -- + - * / % << >> & | ^ == != < > <= >= && ||
  | uop (o : String) (a : Expr)         -- - ~ !
  | here                                -- $
  deriving Inhabited

inductive Arg where
  | r (name : String)                   -- レジスタ名か条件名
  | imm (e : Expr)
  | mem (a : Arg)                       -- (…)
  | idx (r : String) (d : Expr)         -- ix+d。mem の中に置く
  deriving Inhabited

inductive Line where
  | ins (op : String) (args : List Arg)
  | label (name : String)
  | db (es : List Expr)
  | dw (es : List Expr)
  | ds (n : Nat)
  | align (n : Nat)
  | fit (n : Nat)                       -- 続く n バイトが 256 バイト境界をまたぐなら境界まで埋める
  | org (n : Int64)
  | equ (name : String) (e : Expr)
  | rem (s : String)
  deriving Inhabited

/-! ## テキストにする -/

def hex (n : Int64) : String := String.ofList (Nat.toDigits 16 n.toUInt64.toNat)

def showExpr : Expr → String
  | .num n => if n < 10 then toString n else "0x" ++ hex n
  | .sym s => s
  | .add a (.num n) =>
    if n < 0 then s!"{showExpr a}-{-n}"
    else showExpr a ++ "+" ++ (if n < 10 then toString n else "0x" ++ hex n)
  | .add a b => showExpr a ++ "+" ++ showExpr b
  | .lo a => "(" ++ showExpr a ++ ")&255"
  | .hi a => "(" ++ showExpr a ++ ")>>8"
  | .bop o a b => s!"({showExpr a} {o} {showExpr b})"
  | .uop o a => s!"({o}{showExpr a})"
  | .here => "$"

/-- `z` を付けると ZMA の書き方にする -/
def showArg (z : Bool) : Arg → String
  | .r n => n
  | .imm e => showExpr e
  | .mem a => if z then "[" ++ showArg z a ++ "]" else "(" ++ showArg z a ++ ")"
  | .idx r d =>
    match d with
    | .num n => if n < 0 then s!"{r}-{-n}" else r ++ "+" ++ showExpr d
    | _ => r ++ "+" ++ showExpr d

def showIns (z : Bool) (op : String) (args : List Arg) : String :=
  let args : List Arg := match op, args with
    | "jp", [.mem (.r x)] => if z then [.r x] else args
    | _, _ => args
  if args.isEmpty then op else op ++ " " ++ ",".intercalate (args.map (showArg z))

def showLine (z : Bool := false) : Line → String
  | .ins op args => "    " ++ showIns z op args
  | .label l => l ++ ":"
  | .db es => "    " ++ (if z then "defb " else "db ") ++ ",".intercalate (es.map showExpr)
  | .dw es => "    " ++ (if z then "defw " else "dw ") ++ ",".intercalate (es.map showExpr)
  | .ds n => if z then s!"    space {n}" else s!"    ds {n}"
  | .align n => s!"    align {n}"
  | .fit n => s!"    fit {n}"
  | .org n => s!"    org 0x{hex n}"
  | .equ l e => if z then s!"{l} := {showExpr e}" else s!"{l}: equ {showExpr e}"
  | .rem s => "; " ++ s

/-! ## オペランドの分類。番号は命令コードの y, z, p にそのまま入る -/

def r8 : Arg → Option Int64
  | .mem (.r "hl") => some 6
  | .r "b" => some 0 | .r "c" => some 1 | .r "d" => some 2 | .r "e" => some 3
  | .r "h" => some 4 | .r "l" => some 5 | .r "a" => some 7
  | _ => none

def rp : Arg → Option Int64
  | .r "bc" => some 0 | .r "de" => some 1 | .r "hl" => some 2 | .r "sp" => some 3
  | _ => none

def rp2 : Arg → Option Int64
  | .r "bc" => some 0 | .r "de" => some 1 | .r "hl" => some 2 | .r "af" => some 3
  | _ => none

def cc : Arg → Option Int64
  | .r "nz" => some 0 | .r "z" => some 1 | .r "nc" => some 2 | .r "c" => some 3
  | .r "po" => some 4 | .r "pe" => some 5 | .r "p" => some 6 | .r "m" => some 7
  | _ => none

def aluIndex : String → Option Int64
  | "add" => some 0 | "adc" => some 1 | "sub" => some 2 | "sbc" => some 3
  | "and" => some 4 | "xor" => some 5 | "or" => some 6 | "cp" => some 7
  | _ => none

def rotIndex : String → Option Int64
  | "rlc" => some 0 | "rrc" => some 1 | "rl" => some 2 | "rr" => some 3
  | "sla" => some 4 | "sra" => some 5 | "sll" => some 6 | "srl" => some 7
  | _ => none

/-- オペランドのない命令 -/
def plain : String → Option (List Int64)
  | "nop" => some [0x00] | "rlca" => some [0x07] | "rrca" => some [0x0f] | "rla" => some [0x17]
  | "rra" => some [0x1f] | "daa" => some [0x27] | "cpl" => some [0x2f] | "scf" => some [0x37]
  | "ccf" => some [0x3f] | "halt" => some [0x76] | "ret" => some [0xc9] | "exx" => some [0xd9]
  | "di" => some [0xf3] | "ei" => some [0xfb] | "neg" => some [0xed, 0x44] | "retn" => some [0xed, 0x45]
  | "reti" => some [0xed, 0x4d] | "rrd" => some [0xed, 0x67] | "rld" => some [0xed, 0x6f]
  | "ldi" => some [0xed, 0xa0] | "cpi" => some [0xed, 0xa1] | "ini" => some [0xed, 0xa2]
  | "outi" => some [0xed, 0xa3] | "ldd" => some [0xed, 0xa8] | "cpd" => some [0xed, 0xa9]
  | "ind" => some [0xed, 0xaa] | "outd" => some [0xed, 0xab] | "ldir" => some [0xed, 0xb0]
  | "cpir" => some [0xed, 0xb1] | "inir" => some [0xed, 0xb2] | "otir" => some [0xed, 0xb3]
  | "lddr" => some [0xed, 0xb8] | "cpdr" => some [0xed, 0xb9] | "indr" => some [0xed, 0xba]
  | "otdr" => some [0xed, 0xbb]
  | _ => none

/-! ## 1 命令を機械語にする -/

abbrev M := Except String

/-- 番地は 64KB で一周するので、端をまたぐ近いジャンプは届く -/
def wrap (d : Int64) : Int64 :=
  if d > 0x7fff then d - 0x10000 else if d < -0x8000 then d + 0x10000 else d

section
variable (v : Expr → M Int64) (pc : Int64) (op : String) (args : List Arg)

def fail {α} (why : String := "命令が組み立てられない") : M α :=
  .error s!"{why}: {showIns false op args}"

def n8 (e : Expr) : M Int64 := return (← v e) &&& 0xff

def word (e : Expr) : M (List Int64) := do
  let x ← v e
  return [x &&& 0xff, (x >>> 8) &&& 0xff]

def rel (e : Expr) : M Int64 := do
  let d := wrap ((← v e) - pc - 2)
  if d < -128 || d > 127 then fail op args "相対ジャンプが届かない" else return d &&& 0xff

def ld (x y : Arg) : M (List Int64) := do
  match x, y with
  | .r "a", .mem (.r "bc") => return [0x0a]
  | .r "a", .mem (.r "de") => return [0x1a]
  | .mem (.r "bc"), .r "a" => return [0x02]
  | .mem (.r "de"), .r "a" => return [0x12]
  | .r "a", .mem (.imm e) => return 0x3a :: (← word v e)
  | .mem (.imm e), .r "a" => return 0x32 :: (← word v e)
  | .r "i", .r "a" => return [0xed, 0x47]
  | .r "a", .r "i" => return [0xed, 0x57]
  | .r "r", .r "a" => return [0xed, 0x4f]
  | .r "a", .r "r" => return [0xed, 0x5f]
  | .r "hl", .mem (.imm e) => return 0x2a :: (← word v e)
  | .mem (.imm e), .r "hl" => return 0x22 :: (← word v e)
  | .r "sp", .r "hl" => return [0xf9]
  | q, .mem (.imm e) =>
    match rp q with
    | some p => return 0xed :: (0x4b + 16 * p) :: (← word v e)
    | none => fail op args
  | .mem (.imm e), q =>
    match rp q with
    | some p => return 0xed :: (0x43 + 16 * p) :: (← word v e)
    | none => fail op args
  | x, .imm e =>
    match rp x, r8 x with
    | some p, _ => return (0x01 + 16 * p) :: (← word v e)
    | none, some r => return [0x06 + 8 * r, ← n8 v e]
    | none, none => fail op args
  | x, y =>
    match r8 x, r8 y with
    | some a, some b => if a == 6 && b == 6 then fail op args else return [0x40 + 8 * a + b]
    | _, _ => fail op args

def alu (n : Int64) (x : Arg) : M (List Int64) := do
  match r8 x, x with
  | some r, _ => return [0x80 + 8 * n + r]
  | none, .imm e => return [0xc6 + 8 * n, ← n8 v e]
  | none, _ => fail op args

def bitOp (base : Int64) (b : Expr) (x : Arg) : M (List Int64) := do
  match r8 x with
  | some r =>
    let b ← v b
    if b < 0 || b > 7 then fail op args "ビット番号が範囲外"
    else return [0xcb, 0x40 * base + 8 * b + r]
  | none => fail op args

/-- オペランドが 1 つの 8bit 演算と、回転・シフト -/
def oneArg (x : Arg) : M (List Int64) := do
  match aluIndex op, rotIndex op, r8 x with
  | some n, _, _ => alu v op args n x
  | none, some n, some r => return [0xcb, 8 * n + r]
  | _, _, _ => fail op args

/-- オペランドが 1 つの命令。命令の表は、証明で場合分けしやすいように数で分けてある -/
def encode1 (x : Arg) : M (List Int64) := do
  match op, x with
  | "inc", x =>
    match r8 x, rp x with
    | some r, _ => return [0x04 + 8 * r]
    | none, some p => return [0x03 + 16 * p]
    | none, none => fail op args
  | "dec", x =>
    match r8 x, rp x with
    | some r, _ => return [0x05 + 8 * r]
    | none, some p => return [0x0b + 16 * p]
    | none, none => fail op args
  | "jp", .imm e => return 0xc3 :: (← word v e)
  | "jp", .mem (.r "hl") => return [0xe9]
  | "jr", .imm e => return [0x18, ← rel v pc op args e]
  | "djnz", .imm e => return [0x10, ← rel v pc op args e]
  | "call", .imm e => return 0xcd :: (← word v e)
  | "ret", c =>
    match cc c with
    | some y => return [0xc0 + 8 * y]
    | none => fail op args
  | "rst", .imm e => return [0xc7 + (← v e)]
  | "push", q =>
    match rp2 q with
    | some p => return [0xc5 + 16 * p]
    | none => fail op args
  | "pop", q =>
    match rp2 q with
    | some p => return [0xc1 + 16 * p]
    | none => fail op args
  | "im", .imm e =>
    let m ← v e
    if m == 0 then return [0xed, 0x46]
    else if m == 1 then return [0xed, 0x56]
    else if m == 2 then return [0xed, 0x5e]
    else fail op args
  | _, x => oneArg v op args x

/-- オペランドが 2 つの命令 -/
def encode2 (x y : Arg) : M (List Int64) := do
  match op, x, y with
  | "ld", x, y => ld v op args x y
  | "add", .r "hl", q =>
    match rp q with
    | some p => return [0x09 + 16 * p]
    | none => fail op args
  | "adc", .r "hl", q =>
    match rp q with
    | some p => return [0xed, 0x4a + 16 * p]
    | none => fail op args
  | "sbc", .r "hl", q =>
    match rp q with
    | some p => return [0xed, 0x42 + 16 * p]
    | none => fail op args
  | "mulub", .r "a", x@(.r n) =>
    match r8 x with
    | some r => if n == "b" || n == "c" || n == "d" || n == "e" then return [0xed, 0xc1 + 8 * r] else fail op args
    | none => fail op args
  | "muluw", .r "hl", q@(.r n) =>
    match rp q with
    | some p => if n == "bc" || n == "sp" then return [0xed, 0xc3 + 16 * p] else fail op args
    | none => fail op args
  | "jp", c, .imm e =>
    match cc c with
    | some y => return (0xc2 + 8 * y) :: (← word v e)
    | none => fail op args
  | "jr", c, .imm e =>
    match cc c with
    | some y => if y < 4 then return [0x20 + 8 * y, ← rel v pc op args e] else fail op args
    | none => fail op args
  | "call", c, .imm e =>
    match cc c with
    | some y => return (0xc4 + 8 * y) :: (← word v e)
    | none => fail op args
  | "ex", .r "de", .r "hl" => return [0xeb]
  | "ex", .r "af", .r "af'" => return [0x08]
  | "ex", .mem (.r "sp"), .r "hl" => return [0xe3]
  | "in", .r "a", .mem (.imm e) => return [0xdb, ← n8 v e]
  | "out", .mem (.imm e), .r "a" => return [0xd3, ← n8 v e]
  | "in", x, .mem (.r "c") =>
    match r8 x with
    | some r => return [0xed, 0x40 + 8 * r]
    | none => fail op args
  | "out", .mem (.r "c"), x =>
    match r8 x with
    | some r => return [0xed, 0x41 + 8 * r]
    | none => fail op args
  | "bit", .imm b, x => bitOp v op args 1 b x
  | "res", .imm b, x => bitOp v op args 2 b x
  | "set", .imm b, x => bitOp v op args 3 b x
  | _, .r "a", x =>
    match aluIndex op with
    | some n => alu v op args n x
    | none => fail op args
  | _, _, _ => fail op args

/-- HL だけを考えた符号化。IX/IY は `encode` が読み替える -/
def encodeHL : M (List Int64) := do
  match args with
  | [] =>
    match plain op with
    | some b => return b
    | none => fail op args
  | [x] => encode1 v pc op args x
  | [x, y] => encode2 v pc op args x y
  | _ => fail op args

end

/-- IX/IY の前置バイトと変位 -/
structure Index where
  pre : Option Int64 := none
  disp : Option Int64 := none

/-- 前置バイトを決める。IX と IY は混ぜられない -/
def setPrefix (op : String) (args : List Arg) (ix : Index) (r : String) : M Index :=
  let p : Int64 := if r == "ix" then 0xdd else 0xfd
  match ix.pre with
  | some q => if q != p then fail op args "IX と IY は混ぜられない" else pure ix
  | none => pure { ix with pre := some p }

/-- オペランド 1 つの IX/IY を HL に読み替え、前置バイトと変位を集める -/
def indexArg (v : Expr → M Int64) (op : String) (args : List Arg) (ix : Index) (a : Arg) :
    M (Index × Arg) := do
  match a with
  | .r n =>
    if n == "ix" || n == "iy" then return (← setPrefix op args ix n, .r "hl") else return (ix, a)
  | .mem (.r n) =>
    if n == "ix" || n == "iy" then
      let ix ← setPrefix op args ix n
      return (if op != "jp" then { ix with disp := some 0 } else ix, .mem (.r "hl"))
    else return (ix, a)
  | .mem (.idx r e) =>
    let ix ← setPrefix op args ix r
    return ({ ix with disp := some ((← v e) &&& 0xff) }, .mem (.r "hl"))
  | _ => return (ix, a)

/-- `indexArg` を順にかける -/
def readIndex (v : Expr → M Int64) (op : String) (args : List Arg) :
    List Arg → Index → M (Index × List Arg)
  | [], ix => pure (ix, [])
  | a :: rest, ix => do
    let (ix, a) ← indexArg v op args ix a
    let (ix, out) ← readIndex v op args rest ix
    pure (ix, a :: out)

/-- IX/IY は「HL の読み替え」。HL の命令を作り、前置バイトと変位を差し込む -/
def encode (v : Expr → M Int64) (pc : Int64) (op : String) (args : List Arg) : M (List Int64) := do
  let (ix, out) ← readIndex v op args args {}
  let b ← encodeHL v pc op out
  match ix.pre, ix.disp with
  | none, _ => return b
  | some p, none => return p :: b
  | some p, some d =>
    match b with
    | [0xcb, o] => return [p, 0xcb, d, o]
    | o :: rest => return p :: o :: d :: rest
    | [] => fail op args

/-! ## 全体を組み立てる。2 回なめる: 1 回目で番地を決め、2 回目で値を埋める -/

def eval (look : String → M Int64) (pc : Int64) : Expr → M Int64
  | .num n => return n
  | .sym s => look s
  | .add a b => return (← eval look pc a) + (← eval look pc b)
  | .lo a => return (← eval look pc a) &&& 0xff
  | .hi a => return ((← eval look pc a) >>> 8) &&& 0xff
  | .here => return pc
  | .uop o a => do
    let x ← eval look pc a
    return if o == "-" then -x else if o == "~" then ~~~x else if x == 0 then 1 else 0
  | .bop o a b => do
    let x ← eval look pc a
    let y ← eval look pc b
    let t (c : Bool) : Int64 := if c then 1 else 0
    match o with
    | "+" => return x + y
    | "-" => return x - y
    | "*" => return x * y
    | "/" => if y == 0 then .error "0 で割った" else return x / y
    | "%" => if y == 0 then .error "0 で割った" else return x % y
    | "<<" => return x <<< y
    | ">>" => return x >>> y
    | "&" => return x &&& y
    | "|" => return x ||| y
    | "^" => return x ^^^ y
    | "==" => return t (x == y)
    | "!=" => return t (x != y)
    | "<" => return t (x < y)
    | ">" => return t (x > y)
    | "<=" => return t (x ≤ y)
    | ">=" => return t (x ≥ y)
    | "&&" => return t (x != 0 && y != 0)
    | "||" => return t (x != 0 || y != 0)
    | _ => .error s!"知らない演算: {o}"

abbrev Syms := Std.HashMap String Int64

/-- 組み立ての途中の状態。番地 = `base` + 出力の長さ -/
structure Image where
  base : Int64
  buf : ByteArray
  syms : Syms

/-- 1 行を組み立てる -/
def step (final : Bool) (l : Line) (s : Image) : M Image := do
  let ⟨base, buf, syms⟩ := s
  let at_ := base + Int64.ofNat buf.size              -- 行の先頭の番地。式の $ になる
  let look (table : Syms) (here : Int64) (s : String) : M Int64 :=
    match table[s]? with
    | some a => pure a
    | none => if final then .error s!"未定義のラベル: {s}" else pure here
  match l with
  | .ins op args =>
    let bs ← encode (eval (look syms at_) at_) at_ op args
    return ⟨base, bs.foldl (fun buf b => buf.push b.toUInt64.toUInt8) buf, syms⟩
  | .label name =>
    if !final && syms.contains name then .error s!"ラベルが重複: {name}"
    return ⟨base, buf, syms.insert name at_⟩
  | .db es =>
    let buf ← es.foldlM (init := buf) fun buf e => do
      let x ← eval (look syms (base + Int64.ofNat buf.size)) at_ e
      pure (buf.push x.toUInt64.toUInt8)
    return ⟨base, buf, syms⟩
  | .dw es =>
    let buf ← es.foldlM (init := buf) fun buf e => do
      let x ← eval (look syms (base + Int64.ofNat buf.size)) at_ e
      pure ((buf.push x.toUInt64.toUInt8).push (x >>> 8).toUInt64.toUInt8)
    return ⟨base, buf, syms⟩
  | .ds n =>
    let mut out := buf
    for _ in [0:n] do out := out.push 0
    return ⟨base, out, syms⟩
  | .align n =>
    let mut out := buf
    while (base + Int64.ofNat out.size) % Int64.ofNat n != 0 do out := out.push 0
    return ⟨base, out, syms⟩
  | .fit n =>
    let mut out := buf
    if ((base + Int64.ofNat out.size) &&& 0xff) + Int64.ofNat n > 256 then
      while (base + Int64.ofNat out.size) &&& 0xff != 0 do out := out.push 0
    return ⟨base, out, syms⟩
  | .org n => return ⟨n - Int64.ofNat buf.size, buf, syms⟩
  | .equ name e =>
    let x ← eval (look syms at_) at_ e
    return ⟨base, buf, syms.insert name x⟩
  | .rem _ => return s

def pass (final : Bool) (org : Int64) (lines : List Line) (syms0 : Syms) :
    M (ByteArray × Syms) := do
  let s ← lines.foldlM (fun s l => step final l s) ⟨org, ByteArray.empty, syms0⟩
  return (s.buf, s.syms)

def assemble (lines : List Line) (org : Int64 := 0) : M (ByteArray × Syms) := do
  let (_, syms) ← pass false org lines {}
  pass true org lines syms

end Hlang.Asm
