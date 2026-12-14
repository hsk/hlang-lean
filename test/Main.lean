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

/-- ラベルを付けた ZMA 出力の行を組み立て直すと、元のバイナリになることを確かめる
（ラベルなしは `DisProofs` で証明している。ラベルありはテスト） -/
def zmaRoundtrip : IO Bool := do
  let mut seed := 12345
  let mut bad := 0
  let special : Array Nat := #[0xc3, 0xcd, 0x18, 0x20, 0x10, 0xdd, 0xfd, 0xed, 0xcb]
  for trial in [0:200] do
    let mut bytes := ByteArray.empty
    for _ in [0:trial * 3 % 97] do
      seed := (seed * 1103515245 + 12345) % 2147483648
      let r := seed / 65536
      bytes := bytes.push (UInt8.ofNat (if r % 3 == 0 then special[r / 3 % special.size]! else r))
      -- 飛び先がときどき中に入るように、上位バイトを 0 にする
      if r % 5 == 0 then bytes := (bytes.push (UInt8.ofNat (r % 64))).push 0
    let org := if trial % 4 == 0 then 0x10000 - bytes.size else 0
    let data := if trial % 3 == 0 then [(org + 2, org + 11)] else []
    let ok := match assemble (Hlang.Dis.zmaLines bytes org data) (Int64.ofNat org) with
      | .ok (bin, _) => bin == bytes
      | .error _ => false
    if !ok then bad := bad + 1
  IO.println s!"zma: 往復 200 本、不一致 {bad}"
  return bad == 0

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
  let zma ← zmaRoundtrip
  return if bad == 0 && total > 0 && dis && zma then 0 else 1
