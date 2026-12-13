import Hlang.Asm

/-! `showIns` が出す 1 命令の書き方を読み戻す（テスト用。数値とレジスタだけ） -/

namespace Hlang.Asm

def parseNum (s : String) : Option Int64 :=
  if s.startsWith "0x" then
    (s.drop 2).toString.toList.foldlM (init := (0 : Int64)) fun n c =>
      if c.isDigit then some (n * 16 + Int64.ofNat (c.toNat - '0'.toNat))
      else if 'a' ≤ c && c ≤ 'f' then some (n * 16 + Int64.ofNat (c.toNat - 'a'.toNat + 10))
      else none
  else s.toNat?.map Int64.ofNat

private def parseOperand (s : String) : Arg :=
  match parseNum s with
  | some n => .imm (.num n)
  | none =>
    if s.startsWith "ix+" || s.startsWith "iy+" then
      .idx (s.take 2).toString (.num ((parseNum (s.drop 3).toString).getD 0))
    else if s.startsWith "ix-" || s.startsWith "iy-" then
      .idx (s.take 2).toString (.num (-(parseNum (s.drop 3).toString).getD 0))
    else .r s

def parseArg (s : String) : Arg :=
  if s.startsWith "(" && s.endsWith ")" then .mem (parseOperand ((s.drop 1).dropEnd 1).toString)
  else parseOperand s

def parseIns (s : String) : Line :=
  match s.splitOn " " with
  | [op] => .ins op []
  | op :: rest => .ins op (((" ".intercalate rest).splitOn ",").map parseArg)
  | [] => .rem ""

end Hlang.Asm
