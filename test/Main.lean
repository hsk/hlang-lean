import Hlang

/-! OCaml 版の逆アセンブラで作った全命令の表（`test/fixtures/instructions.tsv`）と突き合わせる -/

open Hlang.Asm

def toHex (b : ByteArray) : String :=
  String.join <| b.toList.map fun x =>
    String.ofList [Nat.digitChar (x.toNat / 16), Nat.digitChar (x.toNat % 16)]

def main : IO UInt32 := do
  let text ← IO.FS.readFile "test/fixtures/instructions.tsv"
  let mut total := 0
  let mut bad := 0
  for row in text.splitOn "\n" do
    let [want, src] := row.splitOn "\t" | continue
    total := total + 1
    let line := parseIns src
    let back := ((showLine false line).drop 4).toString
    let got := match assemble [line] with
      | .ok (bin, _) => toHex bin
      | .error e => e
    if got != want || back != src then
      bad := bad + 1
      IO.println s!"NG {src}: want {want}, got {got}"
  IO.println s!"asm: {total} 命令、不一致 {bad}"
  return if bad == 0 && total > 0 then 0 else 1
