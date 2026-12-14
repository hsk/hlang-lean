import Hlang

/-! OCaml 版の逆アセンブラで作った全命令の表（`test/fixtures/instructions.tsv`）と突き合わせる -/

open Hlang.Asm

def toHex (b : ByteArray) : String :=
  String.join <| b.toList.map fun x =>
    String.ofList [Nat.digitChar (x.toNat / 16), Nat.digitChar (x.toNat % 16)]

/-- すべての命令コードを逆アセンブルし、組み立て直して元のバイト列に戻ることを確かめる
（OCaml 版 `test/t_asm.ml` の 1 つめの検査） -/
def disRoundtrip : IO Bool := do
  let org := 0x4000
  let prefixes : List (List UInt8) :=
    [[], [0xcb], [0xed], [0xdd], [0xfd], [0xdd, 0xcb, 0x05], [0xfd, 0xcb, 0xfb]]
  let mut total := 0
  let mut bad := 0
  for pre in prefixes do
    for op in [0:256] do
      let src := ByteArray.mk (pre ++ [UInt8.ofNat op, 0x12, 0x34, 0x56]).toArray
      match Hlang.Dis.dis (fun a => src[a - org]?) org with
      | (.ins name args, len) =>
        total := total + 1
        let want := toHex (src.extract 0 len)
        let got := match assemble [.ins name args] (Int64.ofNat org) with
          | .ok (bin, _) => toHex bin
          | .error e => e
        if got != want then
          bad := bad + 1
          IO.println s!"NG {showLine false (.ins name args)}: want {want}, got {got}"
      | _ => pure ()
  IO.println s!"dis: 往復 {total} 命令、不一致 {bad}"
  return bad == 0 && total > 0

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
  let dis ← disRoundtrip
  return if bad == 0 && total > 0 && dis then 0 else 1
