import HostMixedShutdownJointSource

/-! Replay an ordinary Echo schedule from its decoded handoff.
    If notification is enabled at that point, the corresponding raw
    worker selection reaches an invalid dispatch. This is independent
    of any progress, fairness or global prefix hypothesis. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
open HostReserve.VC.Package.Echo.Parent (emptyObs)
variable {p : Schema.Program} {level minimum slice : Nat}
    {worker caller : Raw.Budget} {o : Heap.Oracle} {m : Mutex.Machine}

namespace Shutdown.Joint
open Mutex.Accept.Continuous
variable {j u : Signal.Joint} {n added : Nat} {xs : List Nat} {ks : List Turn}

namespace Projection
open Offset.Alone (Safe)
variable {i tag : Nat} {yes : Bool} {v : Mutex.Start}
    {b : Raw.Budget} {s t : Mutex.Table} {z : PoolState emptyObs}

open HostReserve.VC (actual)
open Offset ServiceRows ServiceRows.Discharged.Binding QuestionText
variable {req service : HostBox.Request emptyObs} {bs observer bytes : List UInt8}
    {doc : Document} {packet : Packet} {ls : List Ukehi.Line} {profile : String}
    {rows : List (List UInt8)} {pick : Profiles.Policy} {extra : Nat} {prior : Drivers}

def path (p : Schema.Program) (worker : Raw.Budget) (m : Mutex.Machine) :
    Signal.Joint → List (Nat × Bool) → Option Signal.Joint
  | j,[] => some j
  | j,(i,yes)::rest => do
    let u ← Signal.turn p worker m j i yes
    path p worker m u rest

theorem pathPlain {moves : List (Nat × Bool)} (hit : path p worker m j moves = some u) :
    Plain p worker m j u := by
  suffices ∀ s, Plain p worker m s j → Plain p worker m s u from this j .start
  induction moves generalizing j with
  | nil => cases hit; exact fun _ h => h
  | cons x rest ih =>
    obtain ⟨i,yes⟩ := x
    obtain ⟨v,step,tail⟩ := Option.bind_eq_some_iff.mp hit
    exact fun s prior => ih tail s (.next prior step)

variable {a : HostReserve.VC.Input} {tape : Machine.Tape emptyObs} {moves : List (Nat × Bool)}

def refute (p : Schema.Program) (pick : Profiles.Policy) (a : HostReserve.VC.Input)
    (tape : Machine.Tape emptyObs) (o : Heap.Oracle) (minimum extra : Nat) (worker : Raw.Budget)
    (moves : List (Nat × Bool)) (i : Nat) : Option Signal.Joint := do
  guard (Startup.check p && decide (a.fid = 10 ∧ a.args = [] ∧ 1 < a.budget.depth ∧
      1 < a.budget.steps ∧ 1 < a.fuel) && decide (a.next = 0))
  let req := actual a o tape
  let .handoff v := Dispatch.start p req | none
  let m := model p req (Both.fromPolicy pick a) minimum (extra+1) worker
  let j ← path p worker m (Signal.fresh v) moves
  Signal.notify p worker m j i

theorem sourceRejected (source : Transcript.echo bs = some p)
    (hit : refute p pick a tape o minimum extra worker moves i = some u) (prior : Drivers) :
    ¬ Certified bs p (relative (Resuming.driver pick p minimum extra worker prior)) := by
  have decoded := (Transcript.checked source).1
  simp only [refute,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Bool.and_eq_true,decide_eq_true_eq] at hit
  obtain ⟨_,⟨⟨ready,awake⟩,zero⟩,hit⟩ := hit
  change Awake a at awake
  split at hit <;> try contradiction
  rename_i v start
  obtain ⟨u₀,ran,notice⟩ := Option.bind_eq_some_iff.mp hit
  intro certified
  have safe := (Offset.absolute source ready _).mp certified a awake zero emptyObs tape o
  rw [Resuming.atCaller awake] at safe
  simp only [Dispatch.read,EchoLock.decodeExact,decoded,start,Runtime] at safe
  have id : (actual a o tape).fid = 10 := awake.1
  rw [id] at safe
  have clash := (pathPlain ran).excludes installed safe i
  rw [clash] at notice
  contradiction

theorem refuted (receipt : Receipts.Listener.verify bs observer profile bytes rows =
      some (doc,p,packet,ls))
    (hit : refute p pick a tape o minimum extra worker moves i = some u) (prior : Drivers) :
    ¬ Certified bs p (relative (Resuming.driver pick p minimum extra worker prior)) := by
  obtain ⟨_,_,source,_⟩ := Receipts.Listener.checked receipt
  exact sourceRejected source hit prior

#print axioms pathPlain
#print axioms sourceRejected
#print axioms refuted
end Projection
end Shutdown.Joint
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
