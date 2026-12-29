import HostTaskClockDenyPath

/-! The failed-spawn counter selection needs a complete close path
    and a paid fetch-add. Replaying to any shorter same-depth budget
    yields no such increment even if the close was affordable. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC (actual)
open HostReserve.VC.Package.Echo.Parent (root grant emptyObs)
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

variable {p : Schema.Program} {bs : List UInt8} {q : Mutex.Start} {d : Request}
    {rest : Mutex.Machine} {why : Raw.Full.Fault} {drivers : Drivers}

open Mutex.Accept
variable {a : HostBox.Request emptyObs} {worker : Raw.Budget} {s : Setup}
    {x : Delivery} {u : Mutex.Start} {b : Raw.Budget} {n : Nat}

variable {big : Raw.Budget} {charge : Again.Increment}

private theorem closedPath (ran : Again.increment p b q = some charge) :
    Again.ordinary b p [61,62] q = some charge.here := by
  simp only [Again.increment,Option.bind_eq_bind,Option.bind_eq_some_iff] at ran
  obtain ⟨t,path,ran⟩ := ran
  split at ran <;> try contradiction
  obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp ran
  split at ran <;> try contradiction
  obtain ⟨⟨_,_⟩,_,ran⟩ := Option.bind_eq_some_iff.mp ran
  split at ran <;> try contradiction
  simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ran
  obtain ⟨_,_,rfl⟩ := ran
  exact path

theorem incrementAt (ran : Again.increment p b q = some charge) (depth : big.depth = b.depth)
    (began : q.ctrl.ticks ≤ big.steps) :
    Again.increment p big q = if charge.after.ticks ≤ big.steps then some charge else none := by
  have route := closedPath ran
  have next := (segment route depth began).2
  have due := Again.due ran
  have ticks := due.time
  by_cases first : charge.here.ctrl.ticks ≤ big.steps
  · rw [if_pos first] at next
    have room := metered first (show (Raw.step Raw.machine p b {} charge.here.ctrl).status ≠
        .switched by rw [due.running];decide)
    rw [← due.cursor] at room
    split
    next fit =>
      have paid := samePaid (p := p) (unspent (Or.inl due.running)) (room.mpr fit) depth {}
      simpa only [Again.increment,route,next,Option.bind_eq_bind,Option.bind_some,paid] using ran
    next cut =>
      cases actual : Again.increment p big q with
      | none => rfl
      | some other =>
        have same := Option.some.inj (next.symm.trans (closedPath actual))
        have bought := unspent (Or.inl (Again.due actual).running)
        rw [← same] at bought
        exact False.elim (cut (room.mp bought))
  rw [if_neg first] at next
  rw [if_neg (by omega)]
  simp [Again.increment,next]

#print axioms incrementAt
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
