import WindowsScheduleTree
import HostRegistrySource

/-! Check the entry and all task targets in the supplied bytes before
    starting the schedule tree. No seed or scheduling hint is an input. -/
namespace Makoto.S1.Cooperative.Network.Explore
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {C V : Type}

variable [DecidableEq V]

def verify (bs : List UInt8) (depth : Nat) (b : Raw.Budget) (c : Codes V)
    (fuel : Nat) (data : Tapes V) : Option (List (Leaf Raw.Window V)) := do
  let p ← Raw.decodeAll bs
  let i ← p.entry
  guard (Registry.checks p depth && Registry.defined p i)
  explore Raw.machine p b c fuel data (initial Raw.machine p i 0)

variable {bs : List UInt8} {depth fuel : Nat} {b : Raw.Budget} {c : Codes V}
    {data : Tapes V} {leaves : List (Leaf Raw.Window V)}

theorem accepted (ok : verify bs depth b c fuel data = some leaves) :
    ∃ p i, Registry.check bs depth i = some p ∧ p.entry = some i ∧
      explore Raw.machine p b c fuel data (initial Raw.machine p i 0) = some leaves := by
  unfold verify at ok
  cases dec : Raw.decodeAll bs with
  | none => simp [dec] at ok
  | some p =>
    cases root : p.entry with
    | none => simp [dec,root] at ok
    | some i =>
      cases ready : (Registry.checks p depth && Registry.defined p i) with
      | false => simp only [dec,root,Option.bind_eq_bind,Option.bind_some,ready] at ok; contradiction
      | true =>
        refine ⟨p,i,?_,?_,?_⟩
        · simp only [Registry.check,dec,Option.bind_eq_bind,Option.bind_some,ready]; rfl
        · exact root
        · simp only [dec,root,Option.bind_eq_bind,Option.bind_some,ready] at ok; exact ok

#print axioms accepted
end Makoto.S1.Cooperative.Network.Explore
