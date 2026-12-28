import HostFiniteMask

/-! Byte extraction and reconstruction over the typed expression interpreter. -/
namespace Makoto.S1.HostReserve.VC.Package.Codec
open Schema Raw Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem low {x : Int} (lo : 0 ≤ x) (hi : x ≤ 65535) :
    bitwise .band 16 false x 255 = x % 256 := by
  simp only [bitwise,Full.value,Bool.false_eq_true,if_false,BitVec.toNat_and,BitVec.toNat_ofInt]
  have h := Nat.and_two_pow_sub_one_eq_mod x.toNat 8
  change (x.toNat &&& 255) = x.toNat % 256 at h
  change (((x % 65536).toNat &&& 255 : Nat) : Int) = x % 256
  rw [Int.emod_eq_of_lt lo (by omega),h]
  omega

theorem combine {x y : Int} (lx : 0 ≤ x) (hx : x ≤ 255) (ly : 0 ≤ y) (hy : y ≤ 255) :
    bitwise .bor 16 false x (y * 256) = x + 256 * y := by
  simp only [bitwise,Full.value,Bool.false_eq_true,if_false,BitVec.toNat_or,BitVec.toNat_ofInt]
  have h := Nat.two_pow_add_eq_or_of_lt (i := 8) (b := x.toNat) (by change x.toNat < 256; omega) y.toNat
  change 256 * y.toNat + x.toNat = (256 * y.toNat ||| x.toNat) at h
  change (((x % 65536).toNat ||| ((y * 256) % 65536).toNat : Nat) : Int) = x + 256*y
  rw [Int.emod_eq_of_lt lx (by omega),Int.emod_eq_of_lt (by omega) (by omega),
    show (y * 256).toNat = 256 * y.toNat by omega,Nat.or_comm,← h]
  omega

variable [m : Meaning] {p : Schema.Program}

structure Specs (p : Schema.Program) : Prop where
  enc : Law.lookup p 0 [0] Law.encodes = true
  dec : Law.lookup p 1 [0,1] Law.decodes = true

theorem encoded (eqs : Follows p m) (s : Specs p) (x : Image) :
    Meaning.value 0 [x] = .node .list [.int (x.num % 256),.int (x.num / 256)] := by
  have ok := s.enc
  simp only [Law.lookup,Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨f,index,params,body⟩ := ok
  rw [(eqs 0 f _ index).1]
  unfold Law.encodes at body
  split at body <;> try contradiction
  rename_i shape
  rw [shape]
  simp only [mean,View.given,params]
  rw [show "256".toInt?.getD 0 = 256 by cbv]
  rfl

theorem decoded (eqs : Follows p m) (s : Specs p) (x y : Image) :
    Meaning.value 1 [x,y] = .int (x.num + 256*y.num) := by
  have ok := s.dec
  simp only [Law.lookup,Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨f,index,params,body⟩ := ok
  rw [(eqs 1 f _ index).1]
  unfold Law.decodes at body
  split at body <;> try contradiction
  rename_i shape
  rw [shape]
  simp only [mean,View.given,params]
  rw [show "256".toInt?.getD 0 = 256 by cbv]
  rfl

end Makoto.S1.HostReserve.VC.Package.Codec
