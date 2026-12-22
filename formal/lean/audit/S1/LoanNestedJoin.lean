import LoanNestedEdges

/-! A rule for arbitrary intermediate control after the step and
increment. The continuations for ordinary flow and outer continue
each need their own preservation and decrease. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Steps
open Fixture (Row)
open Sequence.Certificates.NestedReceipt
open Control
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000

def Input.value (p : Input) := rows p.a p.b p.c p.d

def Ready (n k i : Int) (r : Input) (s : Frame) :=
  s 0 = some (.num .u8 n) ∧ s 1 = some r.value ∧
  s 2 = some (.num .u8 k) ∧ s 3 = some (.num .u16 i)

/-- Each normal exit from the intermediate code and each transfer
back to the caller loop must preserve the assertion with a smaller
rank. The other exits are excluded. -/
def Join (fragment : Code) :=
  ∀ {q : Goal} {n k i : Int} {r : Input} {s : Frame}, Pass n k i →
    Ready n (k-1) (i+1) r.write s →
    (∀ t, Advance n k i → Ready n (k-1) (i+1) r.write t → q .normal t) →
    (∀ t, Advance n k i → Ready n (k-1) (i+1) r.write t → q (.jump false 0) t) →
    vc fields fragment q s

theorem nested : Join inner := by
  intro q n k i r s gate ready leave resume
  refine ⟨fun _ => Ready n (k-1) (i+1) r.write,⟨0,ready⟩,?_⟩
  rintro _ t ⟨arg,arr,left,total⟩
  refine ⟨n,arg,⟨.Int .U8,rfl,rfl,gate.after.input⟩,⟨by decide,.Bool,rfl,rfl⟩,
    decide (n > 0),⟨rfl,rfl⟩,?_⟩
  rw [gate.inner_test]
  refine ⟨k-1,left,⟨.Int .U8,rfl,rfl,gate.after.output⟩,⟨by decide,.Bool,rfl,rfl⟩,
    decide (k-1 > 0),⟨rfl,rfl⟩,?_⟩
  split
  next took =>
    refine ⟨r.write.a,r.write.b,r.write.c,r.write.d,⟨rfl,arr⟩,?_⟩
    exact leave _ (gate.leave took) ⟨arg,rfl,left,total⟩
  next took =>
    exact resume _ (gate.resume (Bool.eq_false_iff.mpr took)) ⟨arg,arr,left,total⟩

def sequence (fragment : Code) : Code :=
  .seq (.run (.dispatch :: Loop.code.setup))
    (.seq (.loop Loop.code.head 4
      (.seq (.run Loop.code.body) (.seq fragment .skip)))
      (.seq (.run Loop.code.tail) (.seq (.stop (some 3)) .skip)))

def AtHead (n : Int) (p : Input) (rank : Nat) (s : Frame) :=
  ∃ k i : Int, rank = k.toNat ∧ Header n k i ∧ Ready n k i p.write s

theorem restart {n k i : Int} {p : Input} {t : Frame}
    (down : Advance n k i) (state : Ready n (k-1) (i+1) p.write t) :
    ∃ rank, rank < k.toNat ∧ AtHead n p rank t := by
  have lo := down.1.left.1
  have lt := down.2.2
  exact ⟨(k-1).toNat,by omega,k-1,i+1,rfl,down.1,state⟩

#print axioms nested
#print axioms restart
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Steps
