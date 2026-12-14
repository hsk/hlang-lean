import Hlang.Png
import Hlang.Gif

/-! GIF アニメと PNG の連番を行き来する道具。

```
lake exe giftool split 入力.gif 出力フォルダ
lake exe giftool join 出力.gif [--delay 10,20,...] [--loop 回数|none] 画像.png...
```

表示時間の単位は 1/100 秒。`--delay` が 1 つなら全フレームに使う。`--loop 0` は無限に繰り返す。 -/

open Hlang

def usage : String :=
  "使い方:\n  giftool split 入力.gif 出力フォルダ\n" ++
  "  giftool join 出力.gif [--delay 10,20,...] [--loop 回数|none] 画像.png..."

def fail {α} (message : String) : IO α := throw <| IO.userError message

def ok {α} (name : String) : Except String α → IO α
  | .ok a => pure a
  | .error e => fail s!"{name}: {e}"

def number (s : String) : IO Nat :=
  match s.toNat? with
  | some n => pure n
  | none => fail s!"数でない: {s}"

def pad (n : Nat) : String :=
  let s := toString n
  String.ofList (List.replicate (4 - s.length) '0') ++ s

def split (input dir : String) : IO Unit := do
  let anim ← ok input (Gif.decode (← IO.FS.readBinFile input))
  IO.FS.createDirAll dir
  for i in [0:anim.frames.size] do
    let frame := anim.frames[i]!
    let png ← ok input (Png.encode { width := anim.width, height := anim.height, rgba := frame.rgba })
    IO.FS.writeBinFile s!"{dir}/frame_{pad i}.png" png
  let delays := ",".intercalate (anim.frames.toList.map (toString ·.delay))
  let loop := match anim.loop with | some n => toString n | none => "none"
  IO.println s!"{anim.width}x{anim.height}、{anim.frames.size} フレーム"
  IO.println s!"作り直すときの指定: --delay {delays} --loop {loop}"

partial def join (output : String) (args : List String) (delays : List Nat) (loop : Option Nat)
    (files : List String) : IO Unit := do
  match args with
  | "--delay" :: v :: rest => join output rest (← (v.splitOn ",").mapM number) loop files
  | "--loop" :: v :: rest =>
    let loop ← if v == "none" then pure none else some <$> number v
    join output rest delays loop files
  | file :: rest =>
    if file.startsWith "--" then fail s!"指定が分からないか、値がない: {file}\n{usage}"
    join output rest delays loop (files ++ [file])
  | [] =>
    if files.isEmpty then fail usage
    if delays.length != 1 && delays.length != files.length then
      fail s!"--delay は 1 つか、画像と同じ数（{files.length}）にする"
    let mut frames : Array Gif.Frame := #[]
    let mut size : Option (Nat × Nat) := none
    for file in files, i in [0:files.length] do
      let img ← ok file (Png.decode (← IO.FS.readBinFile file))
      if size.any (· != (img.width, img.height)) then fail s!"{file}: 大きさが最初の画像と違う"
      size := some (img.width, img.height)
      frames := frames.push
        { rgba := img.rgba, delay := delays[if delays.length == 1 then 0 else i]! }
    let some (width, height) := size | fail usage
    let gif ← ok output (Gif.encode { width, height, frames, loop })
    IO.FS.writeBinFile output gif
    IO.println s!"{output}: {width}x{height}、{frames.size} フレーム、{gif.size} バイト"

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | ["split", input, dir] => split input dir
    | "join" :: output :: rest => join output rest [10] (some 0) []
    | _ => fail usage
    return 0
  catch e =>
    IO.eprintln (toString e)
    return 1

