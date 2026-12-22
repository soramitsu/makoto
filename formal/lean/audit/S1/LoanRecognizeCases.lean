import LoanRecognizeWitness

/-! Unfold just enough of the recursive syntax reader to reduce the
captured examples in the kernel. Zero falls back to the full reader. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.Recognize
open Control Steps
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

def unroll : Nat → Raw → Fragment
  | 0 => guess
  | n+1 => fun xs => match xs with
    | [] => .skip
    | ⟨.Call ..,_,_⟩ :: xs => .seq .dispatch (unroll n xs)
    | ⟨.While ..,_,_⟩ :: xs => .seq .innerLoop (unroll n xs)
    | ⟨.Continue _,_,_⟩ :: xs => .seq .resume (unroll n xs)
    | ⟨.If _ a b,_,_⟩ :: xs => .seq (.choose (unroll n a) (unroll n b)) (unroll n xs)
    | _ :: xs => unroll n xs

theorem unchanged (n : Nat) : unroll n = guess := by
  induction n with
  | zero => rfl
  | succ n h =>
    funext xs
    rw [unroll,h,guess.eq_def xs]
    cases xs with
    | nil => rfl
    | cons x xs => cases x with
      | mk kind site span => cases kind <;> rfl

theorem first : extract program = some ⟨normal .innerLoop,2⟩ := by
  unfold extract
  rw [← unchanged 3]
  core_refl

theorem second : extract Release.actual = some ⟨normal Release.fragment,3⟩ := by
  unfold extract
  rw [← unchanged 6]
  core_refl

theorem earlier : recognize program = some ⟨normal .innerLoop,2⟩ := by
  apply (recognize_iff _ _).mpr
  exact ⟨first,(connected_iff _).mp (by core_refl),by core_refl,by core_refl⟩

theorem latest : recognize Release.actual = some ⟨normal Release.fragment,3⟩ := by
  apply (recognize_iff _ _).mpr
  exact ⟨second,(connected_iff _).mp (by core_refl),by core_refl,by core_refl⟩

#print axioms earlier
#print axioms latest
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.Recognize
