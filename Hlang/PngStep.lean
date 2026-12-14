import Hlang.DeflateSpec

/-!
8 ビット RGBA の PNG を書き出す手順の、操作的意味論。`others/prolog/png_step.pl` の写し。
実装（`Hlang.Png`, `Hlang.Zlib`）は読み込まない。

3 つの機械（状態と 1 歩の遷移）を順に動かし、最後に枠を組み立てる。

1. `FStep`: 画素の行にフィルタをかけて、生データを作る
2. `LStep`: 生データを、そのままのバイトと「長さと距離」のトークンにする（LZ77）
3. `BStep`: トークンをブロックにして、ビット列を書く

どの遷移を選んでもよい。`Encodes` は、画像から始めてファイルに至る実行があることを表す。
-/

namespace Hlang.PngStep

open Hlang.PngSpec (Be32 Chunk Predict FilterType Rows signature IHDR IDAT IEND)
open Hlang.DeflateSpec

/-- 0 歩以上の遷移 -/
inductive Star {α : Type} (step : α → α → Prop) : α → α → Prop
  | refl {a} : Star step a a
  | head {a b c} : step a b → Star step b c → Star step a c

/-! ## 1. フィルタ -/

inductive FState
  /-- 行の切れ目。残りの行、1 つ上の行、書いた生データ -/
  | rows (rows : List (List UInt8)) (prior out : List UInt8)
  /-- 行の途中。フィルタ番号、行の残り、左、上、左上、いまの行、残りの行、書いた生データ -/
  | line (f : Nat) (xs as bs cs row : List UInt8) (rows : List (List UInt8)) (out : List UInt8)

/-- `fstep` -/
inductive FStep : FState → FState → Prop
  | start {f row rows prior out} :
      FilterType f →
      FStep (.rows (row :: rows) prior out)
        (.line f row ([0, 0, 0, 0] ++ row) prior ([0, 0, 0, 0] ++ prior) row rows
          (out ++ [f.toUInt8]))
  | byte {f x xs a as b bs c cs p row rows out} :
      Predict f a b c p →
      FStep (.line f (x :: xs) (a :: as) (b :: bs) (c :: cs) row rows out)
        (.line f xs as bs cs row rows (out ++ [x - p]))
  | finish {f as bs cs row rows out} :
      FStep (.line f [] as bs cs row rows out) (.rows rows row out)

/-! ## 2. LZ77 -/

inductive Token
  | lit (b : UInt8)
  | copy (len dist : Nat)

/-- 残りの入力、出力済み（直近が先頭）、トークン列 -/
structure LState where
  input : List UInt8
  hist : List UInt8
  tokens : List Token

/-- `lstep` -/
inductive LStep : LState → LState → Prop
  /-- 1 バイトをそのまま出す -/
  | literal {b input hist ts} :
      LStep ⟨b :: input, hist, ts⟩ ⟨input, b :: hist, ts ++ [.lit b]⟩
  /-- 過去にある並びを「長さと距離」で出す -/
  | copy {len dist chunk input hist ts} :
      3 ≤ len → len ≤ 258 → 1 ≤ dist → dist ≤ 32768 → dist ≤ hist.length →
      Copy len dist hist (chunk.reverse ++ hist) →
      LStep ⟨chunk ++ input, hist, ts⟩ ⟨input, chunk.reverse ++ hist, ts ++ [.copy len dist]⟩

/-! ## 3. ブロック -/

/-- トークンの列が出力をどう伸ばすか -/
inductive Expands : List Token → List UInt8 → List UInt8 → Prop
  | nil {h} : Expands [] h h
  | lit {b ts h h'} : Expands ts (b :: h) h' → Expands (.lit b :: ts) h h'
  | copy {len dist ts h h1 h'} :
      Copy len dist h h1 → Expands ts h1 h' → Expands (.copy len dist :: ts) h h'

inductive Mode
  /-- ブロックの切れ目 -/
  | idle
  /-- ハフマン符号のブロックの中。文字と長さの符号長、距離の符号長、最後のブロックか -/
  | inBlock (lit dist : List Nat) (last : Bool)
  /-- 最後のブロックを書き終えた -/
  | done

/-- ブロックを閉じた後の状態 -/
def Mode.after : Bool → Mode
  | false => .idle
  | true => .done

structure BState where
  mode : Mode
  tokens : List Token
  /-- 無圧縮ブロックに書く、残りのバイト -/
  pending : List UInt8
  hist : List UInt8
  bits : List Bool

/-- `bstep` -/
inductive BStep : BState → BState → Prop
  | fixed {ts hist bits f t} (last : Bool) :
      ValidLengths fixedLit → ValidLengths fixedDist → Num 1 last.toNat f → Num 2 1 t →
      BStep ⟨.idle, ts, [], hist, bits⟩
        ⟨.inBlock fixedLit fixedDist last, ts, [], hist, bits ++ f ++ t⟩
  | dynamic {ts hist bits f t lit dist table} (last : Bool) :
      Tables lit dist table → ValidLengths lit → ValidLengths dist →
      Num 1 last.toNat f → Num 2 2 t →
      BStep ⟨.idle, ts, [], hist, bits⟩
        ⟨.inBlock lit dist last, ts, [], hist, bits ++ f ++ t ++ table⟩
  | literal {lit dist last b ts hist bits code} :
      Codeword lit b.toNat code →
      BStep ⟨.inBlock lit dist last, .lit b :: ts, [], hist, bits⟩
        ⟨.inBlock lit dist last, ts, [], b :: hist, bits ++ code⟩
  | copy {lit dist last len d ts hist hist1 bits s base extra code v x distBase distExtra dcode
        dv y} :
      257 ≤ s → lenCodes[s - 257]? = some (base, extra) → Codeword lit s code → Num extra v x →
      distCodes[d]? = some (distBase, distExtra) → Codeword dist d dcode → Num distExtra dv y →
      base + v = len → 0 < distBase + dv → distBase + dv ≤ hist.length →
      Copy len (distBase + dv) hist hist1 →
      BStep ⟨.inBlock lit dist last, .copy len (distBase + dv) :: ts, [], hist, bits⟩
        ⟨.inBlock lit dist last, ts, [], hist1, bits ++ code ++ x ++ dcode ++ y⟩
  | stop {lit dist last ts hist bits code} :
      Codeword lit 256 code →
      BStep ⟨.inBlock lit dist last, ts, [], hist, bits⟩
        ⟨Mode.after last, ts, [], hist, bits ++ code⟩
  /-- トークンを、無圧縮で書くバイトに変える -/
  | take {used ts data hist bits} :
      used ≠ [] → Expands used hist (data.reverse ++ hist) →
      BStep ⟨.idle, used ++ ts, [], hist, bits⟩ ⟨.idle, ts, data, hist, bits⟩
  | stored {ts data rest hist bits f t pad len nlen l n d} (last : Bool) :
      data.length ≤ 65535 → Num 1 last.toNat f → Num 2 0 t →
      pad.length < 8 → (bits.length + 3 + pad.length) % 8 = 0 →
      Num 16 len l → Num 16 nlen n → len + nlen = 65535 → data.length = len → ByteBits data d →
      BStep ⟨.idle, ts, data ++ rest, hist, bits⟩
        ⟨Mode.after last, ts, rest, data.reverse ++ hist, bits ++ f ++ t ++ pad ++ l ++ n ++ d⟩

/-! ## 全体 -/

/-- `encode(幅, 高さ, RGBA, ファイル)` -/
inductive Encodes (w h : Nat) (rgba : List UInt8) : List UInt8 → Prop
  | mk {rows prior raw hist ts hist' bits pad data sum adler wb hb ihdr idat iend} :
      0 < w → 0 < h → w * h ≤ 2 ^ 26 → rgba.length = w * h * 4 → Rows (w * 4) rgba rows →
      Star FStep (.rows rows (List.replicate (w * 4) 0) []) (.rows [] prior raw) →
      Star LStep ⟨raw, [], []⟩ ⟨[], hist, ts⟩ →
      Star BStep ⟨.idle, ts, [], [], []⟩ ⟨.done, [], [], hist', bits⟩ →
      pad.length < 8 → ByteBits data (bits ++ pad) →
      Adler raw 1 0 sum → Be32 sum adler →
      Be32 w wb → Be32 h hb →
      Chunk IHDR (wb ++ hb ++ [8, 6, 0, 0, 0]) ihdr →
      Chunk IDAT (0x78 :: 0x9c :: (data ++ adler)) idat →
      Chunk IEND [] iend →
      Encodes w h rgba (signature ++ ihdr ++ idat ++ iend)

end Hlang.PngStep
