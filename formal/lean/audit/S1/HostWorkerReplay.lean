import HostWorkerHistory
import HostTaskRoundLockPay

/-! Replay ordinary parent choices and checked worker lock answers.
    Only selections of the measured worker have to pass the site test.
    A missing slot, a blocked operation or a fault stops this replay. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open WorkerTurn (Config Mem)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {q v : Start} {m : Mutex.Machine}
    {r t u : Table} {i tag j n : Nat}

open Constructor Entry Dispatch.Rules.Levels Coverage
open Dispatch.Rules.Levels.Rounds (CellOps Log payWorker workerPaid)
variable {a : HostBox.Request emptyObs} {depth minimum slice : Nat} {o : Heap.Oracle}
    {yes : Bool} {xs : List (Nat × Bool)}

theorem cells (p : Schema.Program) (a : HostBox.Request emptyObs) (minimum slice : Nat)
    (worker : Raw.Budget) (k : Nat) (o : Heap.Oracle) :
    CellOps p worker (service p a minimum slice worker k o) := by
  intro q
  have old := (Clock.renewRules p a minimum slice worker).cells q
  simp only [service,Constructor.machine,Constructor.driver,Constructor.fallback,
    Listener.listener,Listener.serve,Listener.offer]
  repeat' first | exact old | exact ⟨trivial,trivial⟩ | split

def choose (p : Schema.Program) (b : Raw.Budget) (m : Mutex.Machine) (r : Table)
    (j tag : Nat) (q : Start) (yes : Bool) :=
  if j = 1 then Tasks.Selection.next m r j tag {grant := yes} (m.dispatch q)
  else payWorker p b m r j

theorem chosen (ops : CellOps p b m) (live : r.tasks.read j = some (.live tag q))
    (ran : choose p b m r j tag q yes = some t) :
    Tasks.Fire m r j tag (m.dispatch q) (.running t) := by
  unfold choose at ran
  split at ran
  · apply Tasks.Selection.fires _ ran
    generalize act : m.dispatch q = op at ran ⊢
    cases op <;> try trivial
    all_goals simp [Tasks.Selection.next] at ran
  obtain ⟨k,w,atRow,_,fire⟩ := (workerPaid ops ran).active
  cases Option.some.inj (atRow.symm.trans live)
  exact fire

def replay (p : Schema.Program) (depth : Nat) (b : Raw.Budget) (m : Mutex.Machine)
    (i : Nat) : List (Nat × Bool) → Table → Option Table
  | [],r => some r
  | (j,yes)::ds,r => do
    let some (.live tag q) := r.tasks.read j | none
    guard (i != j || site p depth q)
    let u ← choose p b m r j tag q yes
    replay p depth b m i ds u

theorem chosenStep (ok : replay p depth b m i ((j,yes)::xs) r = some u)
    (ops : CellOps p b m) :
    ∃ t tag q, r.tasks.read j = some (.live tag q) ∧ (i = j → site p depth q = true) ∧
      Tasks.Fire m r j tag (m.dispatch q) (.running t) ∧ replay p depth b m i xs t = some u := by
  rw [replay] at ok
  split at ok <;> try contradiction
  rename_i tag q live
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Bool.or_eq_true,bne_iff_ne] at ok
  obtain ⟨_,choice,t,ran,rest⟩ := ok
  exact ⟨t,tag,q,live,fun eq => choice.resolve_left (fun ne => ne eq),chosen ops live ran,rest⟩

#print axioms cells
#print axioms chosen
#print axioms chosenStep

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration
