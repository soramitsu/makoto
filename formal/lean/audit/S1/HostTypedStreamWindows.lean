import HostTypedStreamCursors
import HostFuelWindows

/-! Recover the finite answer history from the same oracle at every
    step budget. Lock and selector evidence use that exact prefix,
    including on a stream with no final result. -/
namespace Makoto.S1.Cooperative.Network.Typed.Charge.Stream
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

variable {C V : Type} {cur : Raw.Cursor C} {p : Schema.Program}
    {c : Codes V} {s : System C V} {a : Answer V}
variable [DecidableEq V] {xs : List (Answer V)} {fid depth n m k : Nat} {seed : Seed}
    {read : Nat → Answer V}

def Accounted (cur : Raw.Cursor C) (p : Schema.Program) (depth : Nat)
    (c : Codes V) (fid : Nat) (seed : Seed) (read : Nat → Answer V) :=
  (∀ k, let answers := history read (8*k+3)
        Registry.LockStack.Accounted cur p ⟨k,depth⟩ c fid seed answers ∧
        Registry.Fuel.Complete cur p ⟨k,depth⟩ c fid seed answers) ∧
  ((Forever cur p depth c fid seed read ∧ Forever Raw.source p depth c fid seed read) ∨
    ∃ z, Settled cur p depth c fid seed read z ∧
      Settled Raw.source p depth c fid seed read (observe cur z))

theorem accounted {bs : List UInt8} (ok : Registry.check bs n fid = some p)
    (cur : Raw.Cursor C) (depth : Nat) (c : Codes V) (seed : Seed) (read : Nat → Answer V) :
    Accounted cur p depth c fid seed read := by
  constructor
  · intro k
    exact ⟨Registry.LockStack.accounted ok _ _,Registry.Fuel.complete ok (by simp [length])⟩
  rcases alternatives cur p depth c fid seed read with ⟨all,_⟩ | ⟨_,z,last⟩
  · exact .inl ⟨all,(sameForever _ _ _ _ _ _ _).mp all⟩
  exact .inr ⟨z,last,(sameFinal (cur := cur)).mpr ⟨z,last,rfl⟩⟩

#print axioms accounted
end Makoto.S1.Cooperative.Network.Typed.Charge.Stream
