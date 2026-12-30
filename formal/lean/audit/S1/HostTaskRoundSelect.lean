import HostTaskRoundInventory

/-! A selector with all machine choices, plus a replay with no supplied
    answers. The latter cannot succeed on host or lock actions. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open Cycle (Stamp)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {m : Mutex.Machine} {r t u : Mutex.Table}
    {i j tag : Nat} {q w : Mutex.Start} {s : Stamp}
    {a : HostBox.Request emptyObs} {ds : Schedule}

open Tasks.Selection (Choice Permitted)
variable {c : Choice Raw.Full.Value}

def workerAction : Mutex.Act → Bool
  | .spawn .. | .join .. => false
  | _ => true

theorem workerAction_iff {act : Mutex.Act} : workerAction act = true ↔ NoForkOrJoin act := by
  cases act <;> simp [workerAction,NoForkOrJoin]

def workerChoice (m : Mutex.Machine) (r : Mutex.Table) (i : Nat) (c : Choice Raw.Full.Value) :
    Option Mutex.Table := do
  guard (i != 1)
  let some (.live tag q) := r.tasks.read i | none
  let act := m.dispatch q
  guard (workerAction act)
  Tasks.Selection.next m r i tag c act

theorem workerChoice_iff : workerChoice m r i c = some t ↔ i ≠ 1 ∧
    ∃ tag q, r.tasks.read i = some (.live tag q) ∧ NoForkOrJoin (m.dispatch q) ∧
      Tasks.Selection.next m r i tag c (m.dispatch q) = some t := by
  constructor
  · intro ok
    simp only [workerChoice,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
      bne_iff_ne,workerAction_iff] at ok
    obtain ⟨_,ne,hit⟩ := ok
    split at hit <;> try contradiction
    rename_i tag q live
    simp only [Option.bind_eq_some_iff,Calls.guarded,workerAction_iff] at hit
    obtain ⟨_,allow,step⟩ := hit
    exact ⟨ne,tag,q,live,allow,step⟩
  · rintro ⟨ne,tag,q,live,allow,step⟩
    simp [workerChoice,ne,live,workerAction_iff.mpr allow,step,guard]

theorem chosenWorker (ok : workerChoice m r i c = some t) (valid : Permitted m r i c) :
    WorkerMove m r t i := by
  obtain ⟨ne,tag,q,live,allow,hit⟩ := workerChoice_iff.mp ok
  exact workerMove ne live allow (Tasks.Selection.fires (valid _ _ live) hit)

theorem workerMove_iff : WorkerMove m r t i ↔
    ∃ c, workerChoice m r i c = some t ∧ Permitted m r i c := by
  constructor
  · intro move
    obtain ⟨tag,q,live,allow,fire⟩ := move.active
    obtain ⟨c,valid,hit⟩ := Tasks.Selection.complete fire
    refine ⟨c,workerChoice_iff.mpr ⟨move.other,tag,q,live,allow,hit⟩,?_⟩
    intro tag' q' active
    rw [live] at active
    cases active
    exact valid
  · rintro ⟨_,ok,valid⟩
    exact chosenWorker ok valid

def selectWorker (m : Mutex.Machine) (r : Mutex.Table) (i : Nat) : Option Mutex.Table :=
  workerChoice m r i {}

theorem selectedWorker (ok : selectWorker m r i = some t) : WorkerMove m r t i := by
  obtain ⟨ne,tag,q,live,allow,hit⟩ := workerChoice_iff.mp ok
  apply workerMove ne live allow
  apply Tasks.Selection.fires _ hit
  generalize eq : m.dispatch q = act at hit ⊢
  cases act <;> try trivial
  simp [Tasks.Selection.next] at hit

#print axioms workerAction_iff
#print axioms workerChoice_iff
#print axioms chosenWorker
#print axioms workerMove_iff
#print axioms selectedWorker

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
