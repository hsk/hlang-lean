import Hlang.Asm

/-! 使い方: asmbench ブロック数 [出力の名前]。others/ocaml/asmbench.ml と同じ入力を作る -/

open Hlang.Asm

abbrev Gen := StateM Nat

def rand (n : Nat) : Gen Nat :=
  modifyGet fun s =>
    let s := (s * 1103515245 + 12345) &&& 0x7fffffff
    ((s >>> 16) % n, s)

def num (n : Nat) : Arg := .imm (.num (Int64.ofNat n))
def at_ (r : String) (d : Int64) : Arg := .mem (.idx r (.num d))

def randomIns : Gen Line := do
  match ← rand 16 with
  | 0 => return .ins "ld" [.r "a", num (← rand 256)]
  | 1 => return .ins "ld" [.r "hl", num (← rand 30000)]
  | 2 => return .ins "ld" [.r "b", .mem (.r "hl")]
  | 3 => return .ins "inc" [.r "de"]
  | 4 => return .ins "add" [.r "a", .r "c"]
  | 5 => return .ins "xor" [.r "a"]
  | 6 => return .ins "cp" [num (← rand 256)]
  | 7 => return .ins "push" [.r "bc"]
  | 8 => return .ins "pop" [.r "af"]
  | 9 => return .ins "ld" [at_ "ix" (Int64.ofNat (← rand 100)), .r "a"]
  | 10 =>
    -- OCaml は引数を右から評価するので、iy の変位を先に引く
    let d ← rand 100
    let b ← rand 8
    return .ins "bit" [num b, at_ "iy" (-(Int64.ofNat d))]
  | 11 => return .ins "srl" [.r "h"]
  | 12 => return .ins "ex" [.r "de", .r "hl"]
  | 13 => return .ins "ldir" []
  | 14 => return .ins "out" [.mem (num 0x99), .r "a"]
  | _ => return .ins "sbc" [.r "hl", .r "de"]

def ops : Array String :=
  #["+", "-", "*", "/", "%", "<<", ">>", "&", "|", "^", "==", "!=", "<", ">", "<=", ">=", "&&", "||"]

def label (i : Nat) : String := "L" ++ toString i

def gen (blocks : Nat) : Gen (List Line) := do
  let mut acc : List Line := []
  for i in [0:blocks] do
    if i == blocks / 2 then acc := .org 0x40000000 :: acc
    acc := .label (label i) :: acc
    for _ in [0:12] do
      let l ← randomIns
      acc := l :: acc
    acc := .ins "jr" [.r "nz", .imm (.sym (label i))] :: acc
    let j ← rand (blocks + 1)
    acc := .ins "call" [.imm (.sym (label j))] :: acc
    let j ← rand (blocks + 1)
    acc := .ins "ld" [.r "hl", .imm (.add (.sym (label j)) (.num 3))] :: acc
    acc := .ins "jp" [.r "z", .imm (.sym (label (i + 1)))] :: acc
    acc := .ins "jr" [.imm .here] :: acc
    acc := .db [.lo (.sym (label i)), .hi (.sym (label i)), .uop "~" (.num (Int64.ofNat i))] :: acc
    -- OCaml の評価順（右から）に合わせて、定数を先に引く
    let k ← rand 7
    let o ← rand ops.size
    acc := .dw [.sym (label i), .bop ops[o]! (.sym (label i)) (.num (Int64.ofNat (1 + k)))] :: acc
    acc := .equ ("E" ++ toString i)
      (.bop "&" (.bop "*" (.sym (label i)) (.num 2)) (.num 0xffff)) :: acc
    match ← rand 8 with
    | 0 => acc := .align 4 :: acc
    | 1 => acc := .fit 8 :: acc
    | 2 => acc := .ds 3 :: acc
    | _ => pure ()
  acc := .label (label blocks) :: acc
  acc := .ins "ret" [] :: acc
  return acc.reverse

def main (argv : List String) : IO UInt32 := do
  let blocks := (argv.head?.bind String.toNat?).getD 1000
  let t0 ← IO.monoMsNow
  let lines ← IO.lazyPure fun _ => (gen blocks).run' 1
  let count ← IO.lazyPure fun _ => lines.length
  let t1 ← IO.monoMsNow
  match ← IO.lazyPure fun _ => assemble lines 0x4000 with
  | .error e => IO.eprintln e; return 1
  | .ok (bin, syms) =>
    let t2 ← IO.monoMsNow
    IO.println s!"lines={count} bytes={bin.size} gen_ms={t1 - t0} asm_ms={t2 - t1}"
    if let some name := argv[1]? then
      IO.FS.writeBinFile (name ++ ".bin") bin
      let rows := (syms.toList.map fun (k, v) => s!"{k} {v}\n").toArray.qsort (· < ·)
      IO.FS.writeFile (name ++ ".sym") (String.join rows.toList)
    return 0
