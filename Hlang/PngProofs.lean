import Hlang.Png
import Hlang.ZlibProofs

/-!
`Hlang.Png` の往復の証明。

* `decode_encode`: `encode` が成功したら、その結果を `decode` すると元の画像に戻る
* `roundtrip`: 大きさ（`maxPixels` 以下）と画素データの長さが正しければ、`encode` は必ず成功し、往復する
* `file_size_le`: ファイルは、無圧縮で入れた大きさ（画素＋ヘッダ・CRC）を超えない
-/

namespace Hlang.Png

/-! ## バイト列 -/

theorem get_append_right (a b : ByteArray) (k : Nat) (h : k < b.size) :
    (a ++ b)[a.size + k]! = b[k]! := by
  have h' : a.size + k < (a ++ b).size := by rw [ByteArray.size_append]; omega
  rw [getElem!_pos (a ++ b) (a.size + k) h', getElem!_pos b k h,
    ByteArray.getElem_append_right (by omega)]
  simp

theorem get_append_left (a b : ByteArray) (k : Nat) (h : k < a.size) :
    (a ++ b)[k]! = a[k]! := by
  have h' : k < (a ++ b).size := by rw [ByteArray.size_append]; omega
  rw [getElem!_pos (a ++ b) k h', getElem!_pos a k h, ByteArray.getElem_append_left h]

/-- 途中にある `m` の `k` バイト目 -/
theorem get_middle (a m c : ByteArray) (k : Nat) (h : k < m.size) :
    (a ++ m ++ c)[a.size + k]! = m[k]! := by
  rw [get_append_left _ _ _ (by rw [ByteArray.size_append]; omega), get_append_right _ _ _ h]

theorem be32_middle (a m c : ByteArray) (h : m.size = 4) :
    Zlib.be32 (a ++ m ++ c) a.size = Zlib.be32 m 0 := by
  have h0 := get_middle a m c 0 (by omega)
  rw [Nat.add_zero] at h0
  unfold Zlib.be32
  rw [h0, get_middle a m c 1 (by omega), get_middle a m c 2 (by omega),
    get_middle a m c 3 (by omega)]

/-- 4 バイトの大きい順の表現 -/
def be (v : UInt32) : ByteArray := Zlib.pushBe32 .empty v

theorem pushBe32_eq (b : ByteArray) (v : UInt32) : Zlib.pushBe32 b v = b ++ be v := by
  apply ByteArray.ext
  apply Array.ext'
  simp [Zlib.pushBe32, be, ByteArray.data_push, ByteArray.empty, ByteArray.emptyWithCapacity]
  <;> rfl

theorem size_be (v : UInt32) : (be v).size = 4 := by
  simp [be, Zlib.pushBe32, ByteArray.size_push]

theorem be32_be (v : UInt32) : Zlib.be32 (be v) 0 = v.toNat :=
  Zlib.be32_pushBe32 .empty v

theorem crcFrom_congr (a b : ByteArray) (i j n : Nat) (c : UInt32)
    (h : ∀ k, k < n → a[i + k]! = b[j + k]!) : crcFrom a i n c = crcFrom b j n c := by
  induction n generalizing i j c with
  | zero => rfl
  | succ n ih =>
    have h0 := h 0 (by omega)
    simp only [Nat.add_zero] at h0
    simp only [crcFrom, h0]
    apply ih
    intro k hk
    have := h (k + 1) (by omega)
    rwa [show i + (k + 1) = i + 1 + k by omega, show j + (k + 1) = j + 1 + k by omega] at this

/-! ## チャンク -/

/-- チャンク 1 つのバイト列 -/
def chunkBytes (type : String) (body : ByteArray) : ByteArray :=
  be body.size.toUInt32 ++ (type.toUTF8 ++ body) ++
    be (crc32 (type.toUTF8 ++ body) 0 (type.toUTF8 ++ body).size)

theorem chunk_eq (out : ByteArray) (type : String) (body : ByteArray) :
    chunk out type body = out ++ chunkBytes type body := by
  unfold chunk chunkBytes
  dsimp only
  have e : type.toUTF8.append body = type.toUTF8 ++ body := rfl
  have e' : ∀ x y : ByteArray, x.append y = x ++ y := fun _ _ => rfl
  rw [e, pushBe32_eq, e', pushBe32_eq]
  simp only [ByteArray.append_assoc]

theorem size_chunkBytes (type : String) (body : ByteArray) (h : type.toUTF8.size = 4) :
    (chunkBytes type body).size = 12 + body.size := by
  simp only [chunkBytes, ByteArray.size_append, size_be, h]; omega

/-- ファイル中のチャンクを読むと、長さ・CRC・種類・中身が取り出せる -/
theorem read_chunk (pre post : ByteArray) (type : String) (body : ByteArray)
    (ht : type.toUTF8.size = 4) (hb : body.size < 2 ^ 32) :
    let file := pre ++ chunkBytes type body ++ post
    let len := body.size
    pre.size + 12 + len ≤ file.size ∧
    Zlib.be32 file pre.size = len ∧
    Zlib.be32 file (pre.size + 8 + len)
      = (crc32 file (pre.size + 4) (pre.size + 8 + len)).toNat ∧
    file.extract (pre.size + 4) (pre.size + 8) = type.toUTF8 ∧
    file.extract (pre.size + 8) (pre.size + 8 + len) = body := by
  intro file len
  have hsize : file.size = pre.size + (12 + body.size) + post.size := by
    simp only [file, ByteArray.size_append, size_chunkBytes type body ht]
  have hlen : body.size.toUInt32.toNat = body.size := by
    simp [Nat.mod_eq_of_lt hb]
  let part := type.toUTF8 ++ body
  have hpart : part.size = 4 + body.size := by
    show (type.toUTF8 ++ body).size = _
    rw [ByteArray.size_append, ht]
  let crc := crc32 part 0 part.size
  -- ファイルを、前・長さ・種類と中身・CRC・後ろに分ける
  have f1 : file = pre ++ be body.size.toUInt32 ++ (part ++ be crc ++ post) := by
    simp only [file, chunkBytes, part, crc, ByteArray.append_assoc]
  have f2 : file = (pre ++ be body.size.toUInt32) ++ part ++ (be crc ++ post) := by
    simp only [file, chunkBytes, part, crc, ByteArray.append_assoc]
  have f3 : file = (pre ++ be body.size.toUInt32 ++ part) ++ be crc ++ post := by
    simp only [file, chunkBytes, part, crc, ByteArray.append_assoc]
  have s2 : (pre ++ be body.size.toUInt32).size = pre.size + 4 := by
    rw [ByteArray.size_append, size_be]
  have s3 : (pre ++ be body.size.toUInt32 ++ part).size = pre.size + 8 + body.size := by
    rw [ByteArray.size_append, s2, hpart]; omega
  refine ⟨by omega, ?_, ?_, ?_, ?_⟩
  · rw [f1, be32_middle _ _ _ (size_be _), be32_be, hlen]
  · have left : Zlib.be32 file (pre.size + 8 + len) = crc.toNat := by
      have := be32_middle (pre ++ be body.size.toUInt32 ++ part) (be crc) post (size_be _)
      rw [s3, ← f3, be32_be] at this
      exact this
    have right : crc32 file (pre.size + 4) (pre.size + 8 + len) = crc := by
      show _ = crc32 part 0 part.size
      have e : pre.size + 8 + len - (pre.size + 4) = part.size - 0 := by
        simp only [len, hpart]; omega
      unfold crc32
      rw [e]
      congr 1
      apply crcFrom_congr
      intro k hk
      have := get_middle (pre ++ be body.size.toUInt32) part (be crc ++ post) k (by omega)
      rw [s2, ← f2] at this
      rw [Nat.zero_add]
      exact this
    rw [left, right]
  · have f4 : file = (pre ++ be body.size.toUInt32) ++ type.toUTF8 ++ (body ++ be crc ++ post) := by
      simp only [file, chunkBytes, part, crc, ByteArray.append_assoc]
    rw [f4, ByteArray.append_assoc]
    rw [show pre.size + 4 = (pre ++ be body.size.toUInt32).size + 0 by omega,
      show pre.size + 8 = (pre ++ be body.size.toUInt32).size + 4 by omega,
      ByteArray.extract_append_size_add]
    rw [ByteArray.extract_append_eq_left ht.symm]
  · have f5 : file = (pre ++ be body.size.toUInt32 ++ type.toUTF8) ++ body ++ (be crc ++ post) := by
      simp only [file, chunkBytes, part, crc, ByteArray.append_assoc]
    have s5 : (pre ++ be body.size.toUInt32 ++ type.toUTF8).size = pre.size + 8 := by
      rw [ByteArray.size_append, s2, ht]
    rw [f5, ByteArray.append_assoc]
    rw [show pre.size + 8 = (pre ++ be body.size.toUInt32 ++ type.toUTF8).size + 0 by omega,
      show (pre ++ be body.size.toUInt32 ++ type.toUTF8).size + 0 + len
        = (pre ++ be body.size.toUInt32 ++ type.toUTF8).size + body.size by simp [len],
      ByteArray.extract_append_size_add]
    rw [ByteArray.extract_append_eq_left rfl]

/-- チャンク 1 つを読み進める -/
theorem readChunks_step (pre post : ByteArray) (type : String) (body : ByteArray)
    (ht : type.toUTF8.size = 4) (hb : body.size < 2 ^ 32) (fuel : Nat) (c : Chunks) :
    let file := pre ++ chunkBytes type body ++ post
    let next := readChunks file fuel (pre.size + 12 + body.size)
    readChunks file (fuel + 1) pre.size c =
      if type.toUTF8.data = "IHDR".toUTF8.data then next { c with header := some body }
      else if type.toUTF8.data = "PLTE".toUTF8.data then next { c with palette := body }
      else if type.toUTF8.data = "tRNS".toUTF8.data then next { c with trns := body }
      else if type.toUTF8.data = "IDAT".toUTF8.data then next { c with idat := c.idat ++ body }
      else if type.toUTF8.data = "IEND".toUTF8.data then .ok c
      else if type.toUTF8[0]!.toNat &&& 0x20 = 0 then .error "知らない必須チャンクがある"
      else next c := by
  intro file next
  obtain ⟨h1, h2, h3, h4, h5⟩ := read_chunk pre post type body ht hb
  change pre.size + 12 + body.size ≤ file.size at h1
  change Zlib.be32 file pre.size = body.size at h2
  change Zlib.be32 file (pre.size + 8 + body.size)
    = (crc32 file (pre.size + 4) (pre.size + 8 + body.size)).toNat at h3
  change file.extract (pre.size + 4) (pre.size + 8) = type.toUTF8 at h4
  change file.extract (pre.size + 8) (pre.size + 8 + body.size) = body at h5
  rw [readChunks]
  dsimp only
  rw [ite_eq_right (by omega), h2, ite_eq_right (by omega), ite_eq_right (by simp [file, h3]), h4, h5]

/-! ## 行フィルタ -/

theorem get_extract (data : ByteArray) (i j : Nat) (hj : j < i) (hi : i ≤ data.size) :
    (data.extract 0 i)[j]! = data[j]! := by
  have h1 : j < (data.extract 0 i).size := by simp [ByteArray.size_extract]; omega
  have h2 : j < data.size := by omega
  rw [getElem!_pos (data.extract 0 i) j h1, getElem!_pos data j h2, ByteArray.getElem_extract]
  simp

theorem unfilterRow_spec (data raw : ByteArray) (rowBytes bpp y f : Nat) (hbpp : 0 < bpp)
    (hrow : 0 < rowBytes) (x n : Nat) (hn : y * rowBytes + x + n ≤ data.size)
    (hraw : ∀ k, x ≤ k → k < x + n →
      raw[y * (rowBytes + 1) + 1 + k]! = residual data rowBytes bpp y f k) :
    unfilterRow raw rowBytes bpp y f x n (data.extract 0 (y * rowBytes + x))
      = data.extract 0 (y * rowBytes + x + n) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [unfilterRow]
    have hi : y * rowBytes + x < data.size := by omega
    have le : y * rowBytes + x ≤ data.size := by omega
    have hy : 0 < y → rowBytes ≤ y * rowBytes := fun h => Nat.le_mul_of_pos_left _ h
    have ea : (if x ≥ bpp then (data.extract 0 (y * rowBytes + x))[y * rowBytes + x - bpp]! else 0)
        = (if x ≥ bpp then data[y * rowBytes + x - bpp]! else 0) := by
      split
      · rw [get_extract _ _ _ (by omega) le]
      · rfl
    have eb : (if y > 0 then (data.extract 0 (y * rowBytes + x))[y * rowBytes + x - rowBytes]!
          else 0) = (if y > 0 then data[y * rowBytes + x - rowBytes]! else 0) := by
      split
      · rename_i h
        have := hy h
        rw [get_extract _ _ _ (by omega) le]
      · rfl
    have ec : (if x ≥ bpp ∧ y > 0
          then (data.extract 0 (y * rowBytes + x))[y * rowBytes + x - rowBytes - bpp]! else 0)
        = (if x ≥ bpp ∧ y > 0 then data[y * rowBytes + x - rowBytes - bpp]! else 0) := by
      split
      · rename_i h
        have := hy h.2
        rw [get_extract _ _ _ (by omega) le]
      · rfl
    rw [ea, eb, ec, hraw x (by omega) (by omega)]
    unfold residual
    dsimp only
    rw [UInt8.sub_add_cancel, Zlib.push_extract data _ hi,
      show y * rowBytes + x + 1 = y * rowBytes + (x + 1) by omega,
      ih (x + 1) (by omega) (fun k h1 h2 => hraw k (by omega) (by omega))]
    congr 1
    omega

theorem unfilterRows_spec (data raw : ByteArray) (rowBytes bpp : Nat) (hbpp : 0 < bpp)
    (hrow : 0 < rowBytes) (f : Nat → Nat) (y n : Nat) (hn : (y + n) * rowBytes ≤ data.size)
    (hf : ∀ j, f j ≤ 4)
    (hhead : ∀ j, y ≤ j → j < y + n → raw[j * (rowBytes + 1)]! = (f j).toUInt8)
    (hbody : ∀ j, y ≤ j → j < y + n → ∀ k, k < rowBytes →
      raw[j * (rowBytes + 1) + 1 + k]! = residual data rowBytes bpp j (f j) k) :
    unfilterRows raw rowBytes bpp y n (data.extract 0 (y * rowBytes))
      = .ok (data.extract 0 ((y + n) * rowBytes)) := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    rw [unfilterRows]
    have hfy : (f y).toUInt8.toNat = f y := by
      have := hf y
      simp; omega
    rw [hhead y (by omega) (by omega), hfy, ite_eq_right (by have := hf y; omega)]
    have e1 : (y + 1) * rowBytes = y * rowBytes + rowBytes := Nat.succ_mul _ _
    have hle : (y + 1) * rowBytes ≤ data.size :=
      Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) hn
    have row := unfilterRow_spec data raw rowBytes bpp y (f y) hbpp hrow 0 rowBytes
      (by omega) (fun k _ h => hbody y (by omega) (by omega) k (by omega))
    rw [Nat.add_zero] at row
    rw [row, ← e1, ih (y + 1) (by rwa [show y + 1 + n = y + (n + 1) by omega])
      (fun j h1 h2 => hhead j (by omega) (by omega))
      (fun j h1 h2 => hbody j (by omega) (by omega)),
      show y + 1 + n = y + (n + 1) by omega]

theorem filterRow_toList (data : ByteArray) (rowBytes bpp y f x n : Nat) (out : ByteArray) :
    (filterRow data rowBytes bpp y f x n out).data.toList
      = out.data.toList ++ (List.range' x n).map (residual data rowBytes bpp y f) := by
  induction n generalizing x out with
  | zero => simp [filterRow]
  | succ n ih =>
    rw [filterRow, ih, List.range'_succ]
    simp [ByteArray.data_push]

/-- フィルタをかけた 1 行。先頭はフィルタ番号 -/
def rowList (data : ByteArray) (rowBytes bpp y : Nat) : List UInt8 :=
  (chooseFilter data rowBytes bpp y).toUInt8 ::
    (List.range' 0 rowBytes).map (residual data rowBytes bpp y (chooseFilter data rowBytes bpp y))

theorem length_rowList (data : ByteArray) (rowBytes bpp y : Nat) :
    (rowList data rowBytes bpp y).length = rowBytes + 1 := by
  simp [rowList]

theorem filterRows_toList (data : ByteArray) (rowBytes bpp y n : Nat) (out : ByteArray) :
    (filterRows data rowBytes bpp y n out).data.toList
      = out.data.toList ++ (List.range' y n).flatMap (rowList data rowBytes bpp) := by
  induction n generalizing y out with
  | zero => simp [filterRows]
  | succ n ih =>
    rw [filterRows]
    rw [ih, filterRow_toList, List.range'_succ, List.flatMap_cons]
    simp [rowList, ByteArray.data_push]

theorem length_rows (data : ByteArray) (rowBytes bpp y n : Nat) :
    ((List.range' y n).flatMap (rowList data rowBytes bpp)).length = (rowBytes + 1) * n := by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ, List.flatMap_cons, List.length_append, length_rowList, ih,
      Nat.mul_succ]
    omega

theorem rows_get (data : ByteArray) (rowBytes bpp y n j k : Nat) (hj : j < n)
    (hk : k < rowBytes + 1) :
    ((List.range' y n).flatMap (rowList data rowBytes bpp))[j * (rowBytes + 1) + k]?
      = (rowList data rowBytes bpp (y + j))[k]? := by
  induction n generalizing y j with
  | zero => omega
  | succ n ih =>
    rw [List.range'_succ, List.flatMap_cons]
    cases j with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, Nat.add_zero]
      rw [List.getElem?_append_left (by rw [length_rowList]; exact hk)]
    | succ j =>
      have e : (j + 1) * (rowBytes + 1) + k
          = (rowList data rowBytes bpp y).length + (j * (rowBytes + 1) + k) := by
        rw [length_rowList, Nat.succ_mul]; omega
      rw [e, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        ih (y + 1) j (by omega), show y + 1 + j = y + (j + 1) by omega]

theorem chooseFilter_le (data : ByteArray) (rowBytes bpp y : Nat) :
    chooseFilter data rowBytes bpp y ≤ 4 := by
  unfold chooseFilter
  exact Nat.min_le_right _ _

theorem get_of_toList (a : ByteArray) (i : Nat) (x : UInt8) (h : a.data.toList[i]? = some x) :
    a[i]! = x := by
  rw [Array.getElem?_toList] at h
  obtain ⟨hlt, hx⟩ := Array.getElem?_eq_some_iff.mp h
  rw [getElem!_pos a i hlt]
  exact hx

/-- フィルタをかけてから外すと、元に戻る -/
theorem unfilter_filter (data : ByteArray) (rowBytes bpp height cap : Nat) (hbpp : 0 < bpp)
    (hrow : 0 < rowBytes) (hsize : data.size = rowBytes * height) :
    let raw := filterRows data rowBytes bpp 0 height (ByteArray.emptyWithCapacity cap)
    raw.size = (rowBytes + 1) * height ∧ unfilter raw rowBytes height bpp = .ok data := by
  intro raw
  have hraw : raw.data.toList = (List.range' 0 height).flatMap (rowList data rowBytes bpp) := by
    simp [raw, filterRows_toList, ByteArray.emptyWithCapacity]
    <;> rfl
  refine ⟨?_, ?_⟩
  · have := congrArg List.length hraw
    rw [length_rows] at this
    simpa using this
  have get (j k : Nat) (hj : j < height) (hk : k < rowBytes + 1) (x : UInt8)
      (hx : (rowList data rowBytes bpp j)[k]? = some x) : raw[j * (rowBytes + 1) + k]! = x := by
    apply get_of_toList
    rw [hraw, rows_get data rowBytes bpp 0 height j k hj hk, Nat.zero_add, hx]
  have e : (ByteArray.emptyWithCapacity (rowBytes * height)) = data.extract 0 (0 * rowBytes) := by
    apply ByteArray.ext
    apply Array.ext'
    simp [ByteArray.emptyWithCapacity, ByteArray.data_extract]
    <;> rfl
  unfold unfilter
  rw [e, unfilterRows_spec data raw rowBytes bpp hbpp hrow
    (chooseFilter data rowBytes bpp) 0 height
    (by rw [Nat.zero_add, Nat.mul_comm]; omega) (chooseFilter_le data rowBytes bpp)]
  · have all : data.extract 0 ((0 + height) * rowBytes) = data := by
      rw [Nat.zero_add, Nat.mul_comm, ← hsize, ByteArray.extract_zero_size]
    rw [all]
  · intro j _ hj
    have := get j 0 (by omega) (by omega) (chooseFilter data rowBytes bpp j).toUInt8
      (by simp [rowList])
    rwa [Nat.add_zero] at this
  · intro j _ hj k hk
    have h := get j (1 + k) (by omega) (by omega)
      (residual data rowBytes bpp j (chooseFilter data rowBytes bpp j) k)
      (by rw [Nat.add_comm 1 k]; simp [rowList, hk])
    rwa [show j * (rowBytes + 1) + (1 + k) = j * (rowBytes + 1) + 1 + k by omega] at h

/-! ## 全体の往復 -/

/-- `encode` が書く IHDR の中身 -/
def headerBytes (width height : Nat) : ByteArray :=
  be width.toUInt32 ++ be height.toUInt32 ++ ⟨#[8, 6, 0, 0, 0]⟩

theorem header_spec (width height : Nat) (hw : width < 2 ^ 32) (hh : height < 2 ^ 32) :
    let h := headerBytes width height
    h.size = 13 ∧ Zlib.be32 h 0 = width ∧ Zlib.be32 h 4 = height ∧
    h[8]! = 8 ∧ h[9]! = 6 ∧ h[10]! = 0 ∧ h[11]! = 0 ∧ h[12]! = 0 := by
  intro h
  let tail : ByteArray := ⟨#[8, 6, 0, 0, 0]⟩
  have htail : tail.size = 5 := rfl
  have s8 : (be width.toUInt32 ++ be height.toUInt32).size = 8 := by
    rw [ByteArray.size_append, size_be, size_be]
  have g (k : Nat) (hk : k < 5) : h[8 + k]! = tail[k]! := by
    have := get_append_right (be width.toUInt32 ++ be height.toUInt32) tail k (by omega)
    rwa [s8] at this
  have hwm : width.toUInt32.toNat = width := by simp [Nat.mod_eq_of_lt hw]
  have hhm : height.toUInt32.toNat = height := by simp [Nat.mod_eq_of_lt hh]
  refine ⟨?_, ?_, ?_, g 0 (by omega), g 1 (by omega), g 2 (by omega), g 3 (by omega),
    g 4 (by omega)⟩
  · simp only [h, headerBytes, ByteArray.size_append, size_be]; rfl
  · have := be32_middle .empty (be width.toUInt32) (be height.toUInt32 ++ tail) (size_be _)
    rw [ByteArray.empty_append, ByteArray.size_empty, be32_be, hwm, ← ByteArray.append_assoc]
      at this
    exact this
  · have := be32_middle (be width.toUInt32) (be height.toUInt32) tail (size_be _)
    rw [size_be, be32_be, hhm] at this
    exact this

/-- `encode` が成功したら、その結果を `decode` すると元の画像に戻る -/
theorem decode_encode (img : Image) (file : ByteArray) (h : encode img = .ok file) :
    decode file = .ok img := by
  obtain ⟨width, height, rgba⟩ := img
  unfold encode at h
  dsimp only at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · contradiction
  rename_i hdim
  split at h
  · contradiction
  rename_i hlen
  split at h
  · contradiction
  rename_i hbody
  injection h with h
  -- 検査を通った条件
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hdim
  obtain ⟨⟨hw0, hh0⟩, hmax⟩ := hdim
  have hrgba : rgba.size = width * height * 4 := by simpa using hlen
  have hmaxv : maxPixels = 2 ^ 26 := by decide
  have hwle : width ≤ width * height := Nat.le_mul_of_pos_right _ (by omega)
  have hhle : height ≤ width * height := Nat.le_mul_of_pos_left _ (by omega)
  have hw32 : width < 2 ^ 32 := by omega
  have hh32 : height < 2 ^ 32 := by omega
  -- 画素データ
  generalize hraw : filterRows rgba (width * 4) 4 0 height
    (ByteArray.emptyWithCapacity ((width * 4 + 1) * height)) = raw at h hbody
  obtain ⟨rawsize, hunf⟩ := unfilter_filter rgba (width * 4) 4 height ((width * 4 + 1) * height)
    (by omega) (by omega) (by rw [hrgba, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm height 4])
  rw [hraw] at rawsize hunf
  generalize hz : Zlib.compress raw = body at h hbody
  -- ファイルを 3 つのチャンクに分ける
  have hfile : file = signature ++ chunkBytes "IHDR" (headerBytes width height)
      ++ chunkBytes "IDAT" body ++ chunkBytes "IEND" .empty := by
    rw [← h, chunk_eq, chunk_eq, chunk_eq]
    have e : (Zlib.pushBe32 (Zlib.pushBe32 .empty width.toUInt32) height.toUInt32 |>.push 8 |>.push 6
        |>.push 0 |>.push 0 |>.push 0) = headerBytes width height := by
      apply ByteArray.ext
      apply Array.ext'
      simp [headerBytes, be, Zlib.pushBe32, ByteArray.data_push, ByteArray.empty,
        ByteArray.emptyWithCapacity]
      <;> rfl
    rw [e]
  obtain ⟨h13, gw, gh, g8, g9, g10, g11, g12⟩ := header_spec width height hw32 hh32
  have tIHDR : "IHDR".toUTF8.size = 4 := by decide
  have tIDAT : "IDAT".toUTF8.size = 4 := by decide
  have tIEND : "IEND".toUTF8.size = 4 := by decide
  have hsig : signature.size = 8 := rfl
  have hfsize : file.size = 8 + (12 + 13) + (12 + body.size) + 12 := by
    rw [hfile]
    simp only [ByteArray.size_append, size_chunkBytes _ _ tIHDR, size_chunkBytes _ _ tIDAT,
      size_chunkBytes _ _ tIEND, h13, hsig, ByteArray.size_empty]
  have hchunks : readChunks file file.size 8 {}
      = .ok { header := some (headerBytes width height), idat := body } := by
    obtain ⟨fuel, hfuel⟩ : ∃ fuel, file.size = fuel + 3 := ⟨file.size - 3, by omega⟩
    rw [hfuel]
    -- IHDR
    have s1 := readChunks_step signature (chunkBytes "IDAT" body ++ chunkBytes "IEND" .empty)
      "IHDR" (headerBytes width height) tIHDR (by omega) (fuel + 2) {}
    have f1 : signature ++ chunkBytes "IHDR" (headerBytes width height)
        ++ (chunkBytes "IDAT" body ++ chunkBytes "IEND" .empty) = file := by
      rw [hfile]; simp only [ByteArray.append_assoc]
    dsimp only at s1
    rw [f1, hsig, ite_eq_left rfl] at s1
    rw [s1]
    -- IDAT
    have s2 := readChunks_step (signature ++ chunkBytes "IHDR" (headerBytes width height))
      (chunkBytes "IEND" .empty) "IDAT" body tIDAT (by omega) (fuel + 1)
      { header := some (headerBytes width height) }
    have f2 : signature ++ chunkBytes "IHDR" (headerBytes width height) ++ chunkBytes "IDAT" body
        ++ chunkBytes "IEND" .empty = file := hfile.symm
    have p2 : (signature ++ chunkBytes "IHDR" (headerBytes width height)).size
        = 8 + 12 + (headerBytes width height).size := by
      rw [ByteArray.size_append, size_chunkBytes _ _ tIHDR, hsig]; omega
    dsimp only at s2
    rw [f2, p2, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_left rfl] at s2
    rw [s2]
    -- IEND
    have s3 := readChunks_step (signature ++ chunkBytes "IHDR" (headerBytes width height)
      ++ chunkBytes "IDAT" body) .empty "IEND" .empty tIEND (by decide) fuel
      { header := some (headerBytes width height), idat := .empty ++ body }
    have p3 : (signature ++ chunkBytes "IHDR" (headerBytes width height)
        ++ chunkBytes "IDAT" body).size = 8 + 12 + (headerBytes width height).size + 12 + body.size := by
      rw [ByteArray.size_append, p2, size_chunkBytes _ _ tIDAT]; omega
    dsimp only at s3
    rw [ByteArray.append_empty, f2, p3, ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl] at s3
    rw [s3, ByteArray.empty_append]
  have hsigcheck : (file.extract 0 8).data = signature.data := by
    have : file.extract 0 8 = signature := by
      rw [hfile, ByteArray.append_assoc, ByteArray.append_assoc,
        ByteArray.extract_append_eq_left hsig.symm]
    rw [this]
  have hrow : (width * 4 * 8 + 7) / 8 = width * 4 := by omega
  have hdec : Zlib.decompress body ((width * 4 + 1) * height) = .ok raw := by
    rw [← hz]
    exact Zlib.decompress_compress raw _ (by omega)
  unfold decode
  rw [ite_eq_right (by simpa using hsigcheck), hchunks]
  simp only [bind, Except.bind, pure, Except.pure]
  rw [ite_eq_right (by omega), gw, gh, g8, g9, g10, g11, g12]
  have h8 : (8 : UInt8).toNat = 8 := rfl
  have h6 : (6 : UInt8).toNat = 6 := rfl
  simp only [h8, h6]
  rw [ite_eq_right (by omega), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), hrow, hdec]
  dsimp only
  rw [ite_eq_right (by omega), show max 1 (4 * 8 / 8) = 4 from rfl, hunf]
  dsimp only
  rw [ite_eq_left (by decide)]

/-! ## 必ず成功すること -/

/-- 大きさと画素データの長さが正しい画像は、必ず書き出せる -/
theorem encode_succeeds (img : Image) (hw : 0 < img.width) (hh : 0 < img.height)
    (hmax : img.width * img.height ≤ maxPixels)
    (hlen : img.rgba.size = img.width * img.height * 4) : ∃ file, encode img = .ok file := by
  obtain ⟨width, height, rgba⟩ := img
  dsimp only at hw hh hmax hlen
  have hmaxv : maxPixels = 2 ^ 26 := by decide
  have hraw := (unfilter_filter rgba (width * 4) 4 height ((width * 4 + 1) * height)
    (by omega) (by omega) (by rw [hlen, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm height 4])).1
  have hwle : height ≤ width * height := Nat.le_mul_of_pos_left _ hw
  have hrawsize : (width * 4 + 1) * height ≤ 5 * 2 ^ 26 := by
    have e : (width * 4 + 1) * height = width * height * 4 + height := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_right_comm]
    omega
  have hbody := Zlib.compress_size_le (filterRows rgba (width * 4) 4 0 height
    (ByteArray.emptyWithCapacity ((width * 4 + 1) * height)))
  rw [hraw] at hbody
  have h1 : ¬ (width == 0 || height == 0 || width * height > maxPixels) = true := by
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; omega
  have h2 : ¬ (rgba.size != width * height * 4) = true := by simp [hlen]
  unfold encode
  dsimp only
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by omega)]
  exact ⟨_, rfl⟩

/-- 大きさと画素データの長さが正しい画像は、書き出して読み直すと元に戻る -/
theorem roundtrip (img : Image) (hw : 0 < img.width) (hh : 0 < img.height)
    (hmax : img.width * img.height ≤ maxPixels)
    (hlen : img.rgba.size = img.width * img.height * 4) :
    ∃ file, encode img = .ok file ∧ decode file = .ok img := by
  obtain ⟨file, h⟩ := encode_succeeds img hw hh hmax hlen
  exact ⟨file, h, decode_encode img file h⟩

/-! ## ファイルの大きさの上限 -/

/-- PNG ファイルは、画素データ（各行にフィルタ番号 1 バイトを足したもの）を無圧縮で入れた大きさを
超えない。`6 * (...)` は zlib のブロックのヘッダ、`63` は署名・チャンクの枠と CRC・zlib の枠 -/
theorem file_size_le (img : Image) (file : ByteArray) (h : encode img = .ok file) :
    let raw := (img.width * 4 + 1) * img.height
    file.size ≤ raw + 6 * (raw / 65535 + raw / 16384 + 1) + 63 := by
  obtain ⟨width, height, rgba⟩ := img
  unfold encode at h
  dsimp only at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · contradiction
  rename_i hdim
  split at h
  · contradiction
  rename_i hlen
  split at h
  · contradiction
  injection h with h
  have hrgba : rgba.size = width * height * 4 := by simpa using hlen
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hdim
  obtain ⟨⟨hw0, _⟩, _⟩ := hdim
  have rawsize := (unfilter_filter rgba (width * 4) 4 height ((width * 4 + 1) * height)
    (by omega) (by omega) (by rw [hrgba, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm height 4])).1
  have hz := Zlib.compress_size_le (filterRows rgba (width * 4) 4 0 height
    (ByteArray.emptyWithCapacity ((width * 4 + 1) * height)))
  rw [rawsize] at hz
  have hsig : signature.size = 8 := by decide
  have hhead : (Zlib.pushBe32 (Zlib.pushBe32 .empty width.toUInt32) height.toUInt32 |>.push 8
      |>.push 6 |>.push 0 |>.push 0 |>.push 0).size = 13 := by
    simp [Zlib.pushBe32, ByteArray.size_push]
  dsimp only
  rw [← h, chunk_eq, chunk_eq, chunk_eq]
  simp only [ByteArray.size_append]
  rw [size_chunkBytes "IHDR" _ (by decide), size_chunkBytes "IDAT" _ (by decide),
    size_chunkBytes "IEND" _ (by decide), hsig, hhead, ByteArray.size_empty]
  omega

end Hlang.Png
