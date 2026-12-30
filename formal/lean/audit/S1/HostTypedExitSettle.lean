import HostTypedExitTransport

/-! A reached zero exit certifies the two source drops. Any live
    peer keeps both payloads alive. If the parent clears its auxiliary
    frame and no peers remain, both final drops reclaim the payloads.
    This is a reference-heap consequence of the last visible pool.
    The exit transition itself exposes only the return value. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open HostReserve.VC.Package.Echo.Parent (emptyObs grant root)
open Mutex.Accept Mutex.Accept.Continuous
open Mutex (Start)
open Mutex.Accept.WorkerTurn (Config Mem)
namespace ExitFrames


open Raw.Full.SharedHeap.Schedule (View Aligned)
open Mutex.Lifetime.Retire (erase)
variable {obs target : Machine.Obs} {p : Schema.Program} {q w : Node obs}
    {i j k n tag site level minimum slice : Nat} {r t : Pool obs}
    {base : Driver obs} {worker caller b : Raw.Budget}
    {o : Heap.Oracle} {name : Nat → Nat}
variable {x y : Node obs} {s : S1.Frame}

def Idle (r : Pool obs) :=
  ∀ i tag v, i ≠ 1 → r.tasks.read i ≠ some (.live tag v)

theorem holding (valid : r.tasks.Valid (fun _ _ => True)) (away : i ≠ 1)
    (live : r.tasks.read i = some (.live tag w))
    (slot : k < 48) (seen : j ∈ Mutex.Lifetime.refs id (w.aux k)) :
    Retained (written r q s) j :=
  ⟨i,tag,w,k,(valid.2 _ _ live).1.2,by simpa [written,Tasks.Table.put,away] using live,
    slot,seen⟩

theorem peer (linked : SharedFrames.Linked base x)
    (run : Tasks.Reachable base (Tasks.initial 10 x) (.running r))
    (busy : ¬ Idle r) :
    result r.cells (written r q s) = r.cells := by
  have valid : r.tasks.Valid (fun _ _ => True) := Tasks.Selection.Terminal.Search.bounded run
  apply Classical.byContradiction
  intro changed
  apply busy
  intro i tag w away live
  apply changed
  obtain ⟨_,lock,atom,_⟩ := linked _ run _ _ _ away live
  have stay (j : Nat) (hit : Retained (written r q s) j) :
      (view obs j).count (written r q s) j ≠ 0 := fun h => zero.mp h hit
  have first := stay 1 (holding valid away live (by decide : 1 < 48)
    (by simp [lock,Mutex.Lifetime.refs]))
  have second := stay 2 (holding valid away live (by decide : 2 < 48)
    (by simp [atom,Mutex.Lifetime.refs]))
  simp only [result,after,if_neg first,if_neg second]

theorem returned (parent : r.tasks.read 1 = some (.live 10 q))
    (done : Tasks.Step base (.running r) (.exit (number 0 .U8))) :
    base.dispatch q = .ret (number 0 .U8) := by
  cases done with
  | @schedule _ i tag y _ live fire =>
    generalize eq : base.dispatch y = act at fire
    cases fire with
    | exit id =>
      subst i
      cases parent.symm.trans live
      exact eq

structure Settlement (p : Schema.Program) (r : Pool obs) (q : Node obs) (s : S1.Frame) : Prop where
  steps : ∃ b c, Listener.Positive.dropping (Listener.Positive.next p b q.ctrl) 74 17 = true ∧
    Listener.Positive.dropping (Listener.Positive.next p b (Listener.Positive.next p b q.ctrl))
      75 12 = true ∧ Raw.run Raw.machine p b q.ctrl [{},{},{},{}] = (.returned,c) ∧
    c.ticks = q.ctrl.ticks + 4
  drops : ∃ f, p.fns[10]? = some f ∧ Listener.Positive.dropBoth f q.aux = some s
  ledger : ∃ rx tx n, SharedFrames.Reading r.cells rx tx n ∧ Receipt r q s rx tx n
  last : ∀ j, j = 1 ∨ j = 2 →
    ((result r.cells (written r q s)).read j = none ↔ ¬ Retained (written r q s) j)
  peer : ¬ Idle r → result r.cells (written r q s) = r.cells
  cleared : q.aux = Mutex.Accept.fixed → s = fun _ => none
  removes : q.aux = Mutex.Accept.fixed → Idle r →
    result r.cells (written r q s) = (r.cells.put 2 none).put 1 none

theorem settle (ok : Outcome p base x) (linked : SharedFrames.Linked base x)
    (run : Tasks.Reachable base (Tasks.initial 10 x) (.running r))
    (parent : r.tasks.read 1 = some (.live 10 q))
    (done : Tasks.Step base (.running r) (.exit (number 0 .U8))) :
    ∃ s, Settlement p r q s := by
  have valid : r.tasks.Valid (fun _ _ => True) := Tasks.Selection.Terminal.Search.bounded run
  obtain ⟨⟨v,ctrl,aux,b,c,s,finish⟩,rx,tx,n,read⟩ := ok _ run q parent (returned parent done)
  obtain ⟨f,slot,drops⟩ := finish.release
  rw [aux] at drops
  have record := receipt parent (valid.2 _ _ parent).1.2 drops read
  have clear := fun (eq : q.aux = Mutex.Accept.fixed) => finish.cleared (aux.trans eq)
  refine ⟨s,⟨b,c,?_⟩,⟨f,slot,drops⟩,⟨rx,tx,n,read,record⟩,?_,peer linked run,clear,
    fun eq empty => alone valid (clear eq) empty⟩
  · rw [← ctrl]
    exact ⟨finish.counter,finish.mutex,finish.run,finish.time⟩
  rintro j (rfl|rfl)
  · exact record.mutexDone.trans zero
  exact record.counterDone.trans zero

#print axioms holding
#print axioms peer
#print axioms returned
#print axioms settle
end ExitFrames
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
