import Hlang.Zlib
import Hlang.Png
import Hlang.Gif
import Hlang.JpegFast

/-! `test/check_codecs.py` が呼ぶ道具。最後の引数は、どれも出力先のファイル -/

open Hlang

def ok {α} : Except String α → IO α
  | .ok a => pure a
  | .error e => throw <| IO.userError e

def read := IO.FS.readBinFile
def write := IO.FS.writeBinFile

/-- 元の版と速い版のどちらか、または両方。両方のときは、結果が違えば失敗にする -/
def pick {α} (which : String) (plain fast : Unit → Except String α) (same : α → α → Bool) :
    IO (Except String α) := do
  match which with
  | "plain" => return plain ()
  | "fast" => return fast ()
  | _ =>
    let a := plain ()
    match a, fast () with
    | .ok x, .ok y => if same x y then return a else IO.eprintln "PANIC 速い版の結果が違う"; return a
    | .error x, .error y => if x == y then return a else IO.eprintln "PANIC 速い版のエラーが違う"; return a
    | _, _ => IO.eprintln "PANIC 速い版の成否が違う"; return a

def main : List String → IO Unit
  | ["compress", i, o] => do write o (Zlib.compress (← read i))
  | ["compress-fixed", i, o] => do write o (Zlib.compressFixed (← read i))
  | ["decompress", i, o] => do write o (← ok (Zlib.decompress (← read i) (1 <<< 28)))
  -- PNG を読み、RGBA を raw に、書き直した PNG を o に出す
  | ["png", i, raw, o] => do
    let img ← ok (Png.decode (← read i))
    write raw img.rgba
    write o (← ok (Png.encode img))
  -- GIF を読み、見出し 2 行と全フレームの RGBA を raw に、書き直した GIF を o に出す
  | ["gif", i, raw, o] => do
    let a ← ok (Gif.decode (← read i))
    let loop := match a.loop with | some n => toString n | none => "-"
    let delays := " ".intercalate (a.frames.toList.map (toString ·.delay))
    let header := s!"{a.width} {a.height} {a.frames.size} {loop}\n{delays}\n"
    write raw (a.frames.foldl (fun b f => b.append f.rgba) header.toUTF8)
    write o (← ok (Gif.encode a))
  -- 生の RGBA（1 枚以上を続けたもの）を GIF にする
  | ["gif-from-rgba", w, h, i, o] => do
    let some width := w.toNat? | throw <| IO.userError "幅が数でない"
    let some height := h.toNat? | throw <| IO.userError "高さが数でない"
    let data ← read i
    let size := width * height * 4
    if size == 0 || data.size % size != 0 then throw <| IO.userError "長さが合わない"
    let frames := (Array.range (data.size / size)).map fun k =>
      ({ rgba := data.extract (k * size) ((k + 1) * size) } : Gif.Frame)
    write o (← ok (Gif.encode { width, height, frames }))
  -- JPEG を読み、見出し 1 行と RGBA を raw に出す。which は plain（元の版）、fast（速い版）、both（両方で比べる）
  | ["jpeg", which, i, raw] => do
    let file ← read i
    let img ← ok (← pick which (fun _ => Jpeg.decode file) (fun _ => Jpeg.Fast.decode file)
      fun a b => a.width == b.width && a.height == b.height && a.rgba.data == b.rgba.data)
    write raw (s!"{img.width} {img.height}\n".toUTF8 ++ img.rgba)
  -- 生の RGBA を JPEG にする。sampling は 444 か 420、mode は baseline か progressive
  | ["jpeg-from-rgba", which, w, h, quality, sampling, mode, i, o] => do
    let some width := w.toNat? | throw <| IO.userError "幅が数でない"
    let some height := h.toNat? | throw <| IO.userError "高さが数でない"
    let some quality := quality.toNat? | throw <| IO.userError "品質が数でない"
    let img : Jpeg.Image := { width, height, rgba := ← read i }
    let subsample := sampling == "420"
    let progressive := mode == "progressive"
    write o (← ok (← pick which
      (fun _ => if progressive then Jpeg.encodeProgressive img quality subsample else Jpeg.encode img quality subsample)
      (fun _ => if progressive then Jpeg.Fast.encodeProgressive img quality subsample
        else Jpeg.Fast.encode img quality subsample)
      fun a b => a.data == b.data))
  | _ => throw <| IO.userError "引数が違う"
