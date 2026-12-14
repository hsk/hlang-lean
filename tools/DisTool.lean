import Hlang.Dis
import Hlang.AsmText

/-! Z80 の逆アセンブラ。

```
lake exe z80dis [--zma] [--org 番地] [--data 始め-終わり]... ファイル
```

番地は 10 進か `0x` 付きの 16 進。`--zma` は zma で組み立て直せる形にする。
`--data`（`--zma` のときだけ）は、その範囲（終わりは含まない）を命令にせず `db` にする。 -/

open Hlang

def usage : String :=
  "使い方: z80dis [--zma] [--org 番地] [--data 始め-終わり]... ファイル"

def fail {α} (message : String) : IO α := throw <| IO.userError message

def address (s : String) : IO Nat :=
  match Asm.parseNum s with
  | some n => if 0 ≤ n && n ≤ 0x10000 then pure n.toNatClampNeg else fail s!"番地が範囲外: {s}"
  | none => fail s!"番地が数でない: {s}"

structure Options where
  zma : Bool := false
  org : Nat := 0
  data : List (Nat × Nat) := []
  file : Option String := none

def options : List String → Options → IO Options
  | [], o => pure o
  | "--zma" :: rest, o => options rest { o with zma := true }
  | "--org" :: v :: rest, o => do options rest { o with org := ← address v }
  | "--data" :: v :: rest, o => do
    let [lo, hi] := v.splitOn "-" | fail s!"--data は 始め-終わり の形にする: {v}"
    let range := (← address lo, ← address hi)
    if range.1 ≥ range.2 then fail s!"--data の範囲が空: {v}"
    options rest { o with data := o.data ++ [range] }
  | v :: rest, o => do
    if v.startsWith "--" || o.file.isSome then fail s!"指定が分からないか、値がない: {v}\n{usage}"
    options rest { o with file := some v }

def main (args : List String) : IO UInt32 := do
  try
    let o ← options args {}
    let some file := o.file | fail usage
    if !o.zma && !o.data.isEmpty then fail "--data は --zma と一緒に使う"
    let bin ← IO.FS.readBinFile file
    if o.org + bin.size > 0x10000 then fail "番地が 0xffff を超える"
    IO.print (if o.zma then Dis.zma bin o.org o.data else Dis.listing bin o.org)
    return 0
  catch e =>
    IO.eprintln (toString e)
    return 1
