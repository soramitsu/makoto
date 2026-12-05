import Utf8Pack
namespace Norito.Release.Utf8Pack
open MakotoPkg.m_simdutf8
set_option linter.unusedSimpArgs false
theorem full (xs : List B) (p : Nat) : sf_full_word (source xs) p = value (pack xs p 8) := by
  unfold sf_full_word
  rw [show (p : Int)+1 = ((p+1 : Nat) : Int) by omega,
      show (p : Int)+2 = ((p+2 : Nat) : Int) by omega,
      show (p : Int)+3 = ((p+3 : Nat) : Int) by omega,
      show (p : Int)+4 = ((p+4 : Nat) : Int) by omega,
      show (p : Int)+5 = ((p+5 : Nat) : Int) by omega,
      show (p : Int)+6 = ((p+6 : Nat) : Int) by omega,
      show (p : Int)+7 = ((p+7 : Nat) : Int) by omega]
  simp only [atSource]
  simp only [widen,show (256 : Int) = 2^8 by decide,show (65536 : Int) = 2^16 by decide,
    show (16777216 : Int) = 2^24 by decide,show (4294967296 : Int) = 2^32 by decide,
    show (1099511627776 : Int) = 2^40 by decide,show (281474976710656 : Int) = 2^48 by decide,
    show (72057594037927936 : Int) = 2^56 by decide,shiftWord,joinWord]
  apply congrArg value
  simp only [pack,push,Nat.add_assoc]
  simp only [W,B] at *
  bv_decide (config := {binaryProofs := false, trimProofs := false})
end Norito.Release.Utf8Pack
