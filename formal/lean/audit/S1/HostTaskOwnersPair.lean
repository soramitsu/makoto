import HostTaskOwnersSource
import HostTaskSource

/-! Split an arbitrary list of external references across two package
    entries. A declined fork leaves both portions with the parent.
    A worker keeps its portion during the call, then transfers it
    into its completed slot and back to the joining parent. -/
namespace Makoto.S1.HostReserve.VC.Scheduled.Pair.Owners
open Raw.Full.SharedHeap Raw.Full.SharedHeap.Schedule HostLive HostBox
open Scheduled.Owners
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

variable {p : Schema.Program} {obs : Obs} {a b : Input} {f g : Schema.Func}
  {xs ys : List Nat} {parent child : Answer → Prop} {s : Raw.Full.SharedHeap.State}

/-- References are external to the allocator of each independent call. -/
def view (xs ys : List Nat) (obs : Obs) : Raw.Full.SharedHeap.Schedule.View Pc (Payload obs) where
  stack
    | .fork | .parent none | .done .. => xs ++ ys
    | .parent (some _) | .waiting .. => xs
    | .child | .result _ => ys
    | .bad => []
  result
    | .result _ => ys
    | .done .. => xs ++ ys
    | .offer .. => []

variable [DecidableEq (Payload obs)]

theorem holds :
    Obligations (view xs ys obs) (driver a b obs) (invariant parent child obs) 0 := by
  constructor
  · intro tag pc act legal cmd r s i valid good live
    cases pc with
    | fork =>
      cases cmd
      exact ⟨⟨_,Balance.refl good (xs ++ ys)⟩,⟨_,Balance.refl good (xs ++ ys)⟩⟩
    | parent | child => contradiction
    | waiting j first =>
      cases cmd
      intro v slot
      have done : (invariant parent child obs).result 1 v := (valid.tasks.2 _ _ slot).2.2
      cases v with
      | result => exact ⟨_,Balance.refl good (xs ++ ys)⟩
      | done => exact False.elim (by have : 1 = 0 := done.1; contradiction)
      | offer => contradiction
    | done =>
      cases cmd
      exact fun _ => ⟨_,Balance.refl good (xs ++ ys)⟩
    | result =>
      cases cmd
      exact fun _ => ⟨_,Balance.refl good ys⟩
    | bad => contradiction
  · intro tag pc ans resume s good
    have legal := resume.1
    cases pc with
    | parent worker =>
      cases worker
      · exact ⟨_,Balance.refl good (xs ++ ys)⟩
      · exact ⟨_,Balance.refl good xs⟩
    | child => exact ⟨_,Balance.refl good ys⟩
    | _ => contradiction

theorem pair (l : certified p obs a parent) (r : certified p obs b child)
    (good : Good s) (refs : s.refs.Perm (xs ++ ys)) :
    let D := driver a b obs
    let S := invariant parent child obs
    Checked (lift (view xs ys obs)) (machine p D) (spec p D S) (rights S.permits) 0 (.task .fork) s ∧
    Tasks.Bound.finishes (machine p D) (S.result 0) (ceiling a b) (Tasks.initial 0 (.task .fork)) := by
  have checkedPair := Scheduled.Owners.checked (p := p) (Q := Pc) (D := driver a b obs) (root := 0) (q := Pc.fork) (obligations l r) (holds (xs := xs) (ys := ys))
    rfl (fun _ h => h) good refs
  exact ⟨checkedPair,checkedPair.bounded (localBound sufficient)⟩

variable [Raw.Full.Goal.Meaning]

theorem scheduled (all : ∀ next, Package.AllGoals p next)
    (left : Entry p f a) (right : Entry p g b)
    (pos : 0 < a.budget.depth) (room : 0 < b.budget.depth)
    (good : Good s) (refs : s.refs.Perm (xs ++ ys)) :
    let D := driver a b obs
    let S := invariant (Source.accepts p f a true) (Source.accepts p g b true) obs
    Checked (lift (view xs ys obs)) (machine p D) (spec p D S) (rights S.permits) 0 (.task .fork) s ∧
    Tasks.Bound.finishes (machine p D) (S.result 0) (ceiling a b) (Tasks.initial 0 (.task .fork)) :=
  pair (Source.safe (all _) left pos) (Source.safe (all _) right room) good refs

#print axioms scheduled
end Makoto.S1.HostReserve.VC.Scheduled.Pair.Owners
