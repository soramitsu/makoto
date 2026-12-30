import HostWorkerSignalTrack
import HostTaskVariableRelease

/-! Parent polling needs atomic loads as well as worker increments.
    Recheck the origin of lock calls in the combined driver, allowing
    both atomic operations. No host reply is supplied by the schedule. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open WorkerTurn (Config Mem)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {w : Start} {c z : Config} {m : Mem}


open Listener
open Constructor.Entry.Dispatch.Rules.Levels.Rounds renaming Origin → CallOrigin
open Constructor.Entry.Dispatch.Rules.Levels.Rounds (lockAnswer lockAdmitted)
open Duration (enable possible withWaiter waiterTurn)
variable {base : Mutex.Machine} {r t : Table} {i tag minimum slice : Nat}
    {yes : Bool} {a : HostBox.Request emptyObs} {act : Mutex.Act}

def Origins (p : Schema.Program) (b : Raw.Budget) (base : Mutex.Machine) :=
  ∀ q, CallOrigin p b q (base.dispatch q)

theorem parentOrigin {budget : Raw.Budget}
    (new : Configured.shutdown p budget w = some act ∨ Configured.restore p budget w = some act) :
    CallOrigin p b w act := by
  rcases new with close|resume
  · cases Configured.stopping close with
    | poll read => rw [read.result];trivial
    | _ => trivial
  cases Configured.restored resume <;> trivial

theorem combinedOrigin {depth k : Nat} {o : Heap.Oracle} :
    Origins p b (Configured.combined p a depth minimum slice b k o) := by
  intro q
  let tail := Configured.install p depth minimum slice b
    (Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock.renew p a minimum slice b)
  let entry := Constructor.Entry.recap a k
  let runner := Configured.bound p entry.budget o depth minimum slice tail
  change CallOrigin p b q ((enable p b runner).dispatch q)
  rcases possible q p b runner with same|⟨_,_,step,_⟩
  · rw [same]
    rcases Configured.alternatives (q := q) (m := tail) (p := p) (b := entry.budget)
        (o := o) (depth := depth) (minimum := minimum) (slice := slice) with
      old|new
    · rw [show runner.dispatch q = _ from old]
      exact (waiterTurn (a := a) (b := b) (depth := depth) (minimum := minimum)
        (slice := slice) (k := k) (o := o) q).2.1
    exact parentOrigin new
  rw [step]
  trivial

theorem boundOrigin : Origins p b (Configured.activeAt p a minimum slice b) :=
  combinedOrigin

def select (p : Schema.Program) (b : Raw.Budget) (base : Mutex.Machine) (r : Table)
    (i tag : Nat) (w : Start) (yes : Bool) : Option Table :=
  match base.dispatch w with
  | .withLock id ty call => do
    let answer ← lockAnswer p b r w
    Tasks.Selection.next base r i tag answer (.withLock id ty call)
  | op => Tasks.Selection.next base r i tag {grant := yes} op

theorem selected (law : Origins p b base) (hit : select p b base r i tag w yes = some t) :
    Tasks.Fire base r i tag (base.dispatch w) (.running t) := by
  unfold select at hit
  split at hit
  · rename_i id ty call step
    obtain ⟨x,ok,run⟩ := Option.bind_eq_some_iff.mp hit
    have origin := law w
    rw [step] at origin ⊢
    exact Tasks.Selection.fires (lockAdmitted origin ok) run
  exact Configured.firing hit


#print axioms parentOrigin
#print axioms combinedOrigin
#print axioms boundOrigin
#print axioms selected
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal
