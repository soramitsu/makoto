import HostTaskClockAccept
import HostTaskClockPair
import HostCellRunBudget

/-! Transport the successful publication and source option branch
    of either Echo cell when the parent receives more steps. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC (actual)
open HostReserve.VC.Package.Echo.Parent (root grant emptyObs)
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

variable {p : Schema.Program} {bs : List UInt8} {q : Mutex.Start} {d : Request}
    {rest : Mutex.Machine} {why : Raw.Full.Fault} {drivers : Drivers}

variable {b budget : Raw.Budget} {u : Mutex.Start} {k : Tasks.Kind} {x : Wrap}
    {ctrl : Raw.Config Raw.Window} {op : EchoShared.Op} {adv : Raw.Advice}

theorem laterAdvance (ok : advance p b q op adv = some ctrl)
    (le : b.steps ≤ budget.steps) (depth : b.depth = budget.depth) :
    advance p budget q op adv = some ctrl := by
  have room := (stepped ok).2.2.2.1
  have room' := StepBudget.available le room
  have same := samePaid (p := p) room room' depth.symm adv
  simpa only [advance,room,room',same] using ok

theorem laterGrant (ok : unwrapPath p b q k true = some ctrl)
    (le : b.steps ≤ budget.steps) (depth : b.depth = budget.depth) :
    unwrapPath p budget q k true = some ctrl := by
  simp only [unwrapPath,ite_true,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Calls.guarded,beq_iff_eq] at ok ⊢
  obtain ⟨c,started,_,first,_,pop,last⟩ := ok
  have a := Raw.continuedStep (cur := Raw.machine) (p := p) (a := {}) (c := c)
    le depth (by rw [first];rfl)
  have z := Raw.continuedStep (cur := Raw.machine) (p := p) (a := {})
    (c := (Raw.step Raw.machine p b {} c).state) le depth (by rw [pop];rfl)
  refine ⟨c,laterAdvance started le depth,(),?_,(),?_,?_⟩
  · rw [a]; exact first
  · rw [a,z]; exact pop
  rw [a,z]
  exact laterAdvance last le depth

theorem laterOption (ok : unwrap p b q k = some (u,none))
    (le : b.steps ≤ budget.steps) (depth : b.depth = budget.depth) :
    unwrap p budget q k = some (u,none) := by
  simp only [unwrap,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def] at ok ⊢
  obtain ⟨i,ready,v,s,read,ok⟩ := ok
  refine ⟨i,ready,v,s,read,?_⟩
  split at ok
  case isFalse =>
    cases k <;> simp [Option.bind_eq_some_iff] at ok
  rename_i granted
  rw [if_pos granted]
  simp only [Option.bind_eq_some_iff] at ok ⊢
  obtain ⟨j,clear,t,boundAt,value,has,l,localOk,c,path,out,moved,endFrame,done,eq⟩ := ok
  exact ⟨j,clear,t,boundAt,value,has,l,localOk,c,laterGrant path le depth,out,moved,endFrame,done,eq⟩

theorem laterMake (ok : make p b q = some d) (le : b.steps ≤ budget.steps)
    (depth : b.depth = budget.depth) (id : Nat) :
    make p budget q = some d ∧ registered p budget q d id = registered p b q d id := by
  obtain ⟨_,_,called,_⟩ := (prepared ok).source
  have room := called.room
  have room' := Nat.lt_of_lt_of_le room le
  obtain ⟨same,afterCall⟩ := sameMake room room' depth p d id
  exact ⟨same.trans ok,afterCall⟩

theorem laterWrapper (ok : wrapper p b q = some x) (le : b.steps ≤ budget.steps)
    (depth : b.depth = budget.depth) (o : Heap.Oracle) :
    wrapper p budget q = some x ∧ result p budget q x o = result p b q x o := by
  obtain ⟨_,_,_,_,called,_⟩ := (verified ok).call
  have room := called.room
  have room' := Nat.lt_of_lt_of_le room le
  obtain ⟨same,afterCall⟩ := sameWrapper room room' depth p x o
  exact ⟨same.trans ok,afterCall⟩

#print axioms laterAdvance
#print axioms laterGrant
#print axioms laterOption
#print axioms laterMake
#print axioms laterWrapper
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
