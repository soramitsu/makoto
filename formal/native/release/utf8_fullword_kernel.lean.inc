import Lean
import Std.Tactic.BVDecide
import Utf8Pack
namespace Norito.Release.Utf8Pack
open MakotoPkg.m_simdutf8
set_option linter.unusedSimpArgs false
private theorem reverseEight (a b c d e f g h : W) :
    a ||| b ||| c ||| d ||| e ||| f ||| g ||| h =
    h ||| g ||| f ||| e ||| d ||| c ||| b ||| a := by
  conv =>
    rhs
    rw [BitVec.or_comm _ a, BitVec.or_comm _ b, BitVec.or_comm _ c,
      BitVec.or_comm _ d, BitVec.or_comm _ e, BitVec.or_comm _ f, BitVec.or_comm h g]
  simp only [BitVec.or_assoc]

private theorem composeWords (a b c d e f g h : W) :
    a ||| (b <<< 8) ||| (c <<< 16) ||| (d <<< 24) ||| (e <<< 32) ||| (f <<< 40) ||| (g <<< 48) ||| (h <<< 56) =
      (((((((((((((((((0 : W) <<< 8) ||| h) <<< 8) ||| g) <<< 8) ||| f) <<< 8) ||| e) <<< 8) ||| d) <<< 8) ||| c) <<< 8) ||| b) <<< 8) ||| a) := by
  rw [show ((0 : W) <<< (8 : Nat)) = (0 : W) by decide,
      show (0 : W) ||| h = h from BitVec.zero_or]
  simp only [BitVec.shiftLeft_or_distrib]
  simp only [← BitVec.shiftLeft_add _ 8 8, ← BitVec.shiftLeft_add _ 16 8, ← BitVec.shiftLeft_add _ 24 8,
    ← BitVec.shiftLeft_add _ 32 8, ← BitVec.shiftLeft_add _ 40 8, ← BitVec.shiftLeft_add _ 48 8, Nat.reduceAdd]
  exact reverseEight _ _ _ _ _ _ _ _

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
  exact composeWords _ _ _ _ _ _ _ _
end Norito.Release.Utf8Pack
#print axioms Norito.Release.Utf8Pack.full
