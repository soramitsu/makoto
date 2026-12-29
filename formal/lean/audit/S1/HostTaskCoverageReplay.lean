import HostTaskCoverageFault

/-! A finite sequence of ordinary selections gives a counterexample
    only when every choice fires and the last action actually faults.
    No abstract lock or host response is supplied here. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC (actual)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {p : Schema.Program} {f : Func} {obs : Machine.Obs}
    {a : HostBox.Request obs} {q : Node obs} {rest : Driver obs}
    {bs : List UInt8} {why : Raw.Full.Fault} {limit : Bool}
    {input : HostReserve.VC.Input} {o : Heap.Oracle} {tape : Machine.Tape obs}

open Tasks.Selection.Terminal (Decision play runOne)
variable {m : Driver obs} {x y z : PoolState obs}
    {i : Nat} {choice : Bool} {ds : List (Nat × Bool)}

def decision (i : Nat) (choice : Bool) : Decision Raw.Full.Value Raw.Full.Fault :=
  (i,.normal {grant := choice})

theorem fired (hit : runOne m x (decision i choice) = some y) : Tasks.Step m x y := by
  cases x with
  | exit | fault => contradiction
  | running r =>
    simp only [runOne,decision] at hit
    split at hit <;> try contradiction
    rename_i tag u active
    apply Tasks.Step.schedule active
    apply Tasks.Selection.Terminal.sound _ hit
    generalize eq : m.dispatch u = act at hit ⊢
    cases act <;> try trivial
    simp [Tasks.Selection.Terminal.applyAt,Tasks.Selection.next,Tasks.Selection.Terminal.stop] at hit

def execute (m : Driver obs) (x : PoolState obs) (ds : List (Nat × Bool)) :=
  play m x (ds.map fun d => decision d.1 d.2)

theorem replayed (hit : execute m x ds = some y) :
    Tasks.Reachable m z x → Tasks.Reachable m z y := by
  induction ds generalizing x with
  | nil => cases hit; exact id
  | cons d ds ih =>
    obtain ⟨i,c⟩ := d
    simp only [execute,List.map_cons,play,Option.bind_eq_some_iff] at hit
    obtain ⟨u,first,rest⟩ := hit
    exact fun prior => ih rest (prior.step (fired first))

def observe (bs : List UInt8) (p : Schema.Program) (a : HostBox.Request obs)
    (rest : Driver obs) (ds : List (Nat × Bool)) : Option (PoolState obs) :=
  match Dispatch.read bs a with
  | .handoff q => execute (machine p a.budget a.oracle rest) (Tasks.initial a.fid q) ds
  | _ => none

theorem observed (hit : observe bs p a rest ds = some (.fault why)) :
    FailedRun bs p a rest why := by
  unfold observe at hit
  split at hit <;> try contradiction
  exact ⟨_,by assumption,replayed hit .refl⟩

#print axioms fired
#print axioms replayed
#print axioms observed
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage
