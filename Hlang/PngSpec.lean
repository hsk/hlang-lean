/-!
8 ビット RGBA の PNG の仕様（規則で書いた関係）。`others/prolog/png_spec.pl` の写し。

構成子は Prolog の節と 1 対 1 に対応する。実装（`Hlang.Png`）は読み込まないので、
仕様だけを読んで正しさを判断できる。

関係は、正しい書き出し方をすべて認める。行ごとのフィルタはどれを選んでもよく、
IDAT はいくつに分けてもよい。zlib の層は、引数の関係 `Zlib 生データ 圧縮データ` で受け取る。
-/

namespace Hlang.PngSpec

/-! ## 整数と CRC-32 -/

/-- 4 バイトの大きい順の整数（`be32`） -/
inductive Be32 : Nat → List UInt8 → Prop
  | mk (b3 b2 b1 b0 : UInt8) :
      Be32 (b3.toNat * 2 ^ 24 + b2.toNat * 2 ^ 16 + b1.toNat * 2 ^ 8 + b0.toNat) [b3, b2, b1, b0]

/-- CRC を 1 ビット進める（`crc_step`） -/
inductive CrcStep : UInt32 → UInt32 → Prop
  | even {c} : c &&& 1 = 0 → CrcStep c (c >>> 1)
  | odd {c} : c &&& 1 = 1 → CrcStep c ((0xedb88320 : UInt32) ^^^ (c >>> 1))

/-- `crc_steps` -/
inductive CrcSteps : Nat → UInt32 → UInt32 → Prop
  | zero {c} : CrcSteps 0 c c
  | succ {n c c1 c2} : CrcStep c c1 → CrcSteps n c1 c2 → CrcSteps (n + 1) c c2

/-- `crc_bytes` -/
inductive CrcBytes : List UInt8 → UInt32 → UInt32 → Prop
  | nil {c} : CrcBytes [] c c
  | cons {b bs c c1 c2} :
      CrcSteps 8 (c ^^^ b.toUInt32) c1 → CrcBytes bs c1 c2 → CrcBytes (b :: bs) c c2

/-- `crc` -/
inductive Crc : List UInt8 → UInt32 → Prop
  | mk {bytes c} : CrcBytes bytes 0xffffffff c → Crc bytes (c ^^^ 0xffffffff)

/-! ## 行のフィルタ -/

/-- `distances` の PA, PB, PC。a + b - c と、a, b, c との距離 -/
def distA (_a b c : UInt8) : Nat := ((b.toNat : Int) - c.toNat).natAbs
def distB (a _b c : UInt8) : Nat := ((a.toNat : Int) - c.toNat).natAbs
def distC (a b c : UInt8) : Nat := ((a.toNat : Int) + b.toNat - 2 * c.toNat).natAbs

/-- `paeth`。a は左、b は上、c は左上。a + b - c に最も近いもので、同じ距離なら a, b, c の順 -/
inductive Paeth (a b c : UInt8) : UInt8 → Prop
  | left : distA a b c ≤ distB a b c → distA a b c ≤ distC a b c → Paeth a b c a
  | up : (distA a b c > distB a b c ∨ distA a b c > distC a b c) →
      distB a b c ≤ distC a b c → Paeth a b c b
  | corner : (distA a b c > distB a b c ∨ distA a b c > distC a b c) →
      distB a b c > distC a b c → Paeth a b c c

/-- `predict(フィルタ, 左, 上, 左上, 予測値)`。`filter_type` はこの 5 つ -/
inductive Predict : Nat → UInt8 → UInt8 → UInt8 → UInt8 → Prop
  | none {a b c} : Predict 0 a b c 0
  | sub {a b c} : Predict 1 a b c a
  | up {a b c} : Predict 2 a b c b
  | average {a b c} : Predict 3 a b c ((a.toNat + b.toNat) / 2).toUInt8
  | paeth {a b c p} : Paeth a b c p → Predict 4 a b c p

/-- `filter_type` -/
inductive FilterType : Nat → Prop
  | none : FilterType 0
  | sub : FilterType 1
  | up : FilterType 2
  | average : FilterType 3
  | paeth : FilterType 4

/-- `line(フィルタ, 行, 左, 上, 左上, 結果)` -/
inductive Line (f : Nat) :
    List UInt8 → List UInt8 → List UInt8 → List UInt8 → List UInt8 → Prop
  | nil {as bs cs} : Line f [] as bs cs []
  | cons {x xs a as b bs c cs p ys} :
      Predict f a b c p → Line f xs as bs cs ys →
      Line f (x :: xs) (a :: as) (b :: bs) (c :: cs) ((x - p) :: ys)

/-- `scanlines(行の列, 1 つ上の行, フィルタ後のバイト列)` -/
inductive Scanlines : List (List UInt8) → List UInt8 → List UInt8 → Prop
  | nil {prior} : Scanlines [] prior []
  | cons {row rows prior f line rest} :
      FilterType f →
      Line f row ([0, 0, 0, 0] ++ row) prior ([0, 0, 0, 0] ++ prior) line →
      Scanlines rows row rest →
      Scanlines (row :: rows) prior (f.toUInt8 :: (line ++ rest))

/-- `rows(N, データ, 行の列)` -/
inductive Rows (n : Nat) : List UInt8 → List (List UInt8) → Prop
  | nil : Rows n [] []
  | cons {row rest rows} :
      row ≠ [] → row.length = n → Rows n rest rows → Rows n (row ++ rest) (row :: rows)

/-! ## ファイル -/

/-- `chunk(種類, 本体, バイト列)`: 長さ、種類、本体、CRC -/
inductive Chunk (type body : List UInt8) : List UInt8 → Prop
  | mk {len crc tail} :
      body.length < 2 ^ 31 → Be32 body.length len → Crc (type ++ body) crc →
      Be32 crc.toNat tail → Chunk type body (len ++ type ++ body ++ tail)

def IHDR : List UInt8 := [73, 72, 68, 82]
def IDAT : List UInt8 := [73, 68, 65, 84]
def IEND : List UInt8 := [73, 69, 78, 68]

/-- `idats(圧縮データ, バイト列)`: 1 個以上の IDAT。本体をつなげたものが圧縮データ -/
inductive Idats : List UInt8 → List UInt8 → Prop
  | one {z bytes} : Chunk IDAT z bytes → Idats z bytes
  | more {d z c rest} : Chunk IDAT d c → Idats z rest → Idats (d ++ z) (c ++ rest)

def signature : List UInt8 := [0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a]

/-- `png(Zlib, 幅, 高さ, RGBA, ファイル)` -/
inductive Png (Zlib : List UInt8 → List UInt8 → Prop) (w h : Nat) (rgba : List UInt8) :
    List UInt8 → Prop
  | mk {wb hb ihdr z idats iend raw rows} :
      0 < w → 0 < h → w * h ≤ 2 ^ 26 → rgba.length = w * h * 4 →
      Be32 w wb → Be32 h hb →
      Chunk IHDR (wb ++ hb ++ [8, 6, 0, 0, 0]) ihdr →
      Idats z idats →
      Chunk IEND [] iend →
      Zlib raw z →
      Rows (w * 4) rgba rows →
      Scanlines rows (List.replicate (w * 4) 0) raw →
      Png Zlib w h rgba (signature ++ ihdr ++ idats ++ iend)

end Hlang.PngSpec
