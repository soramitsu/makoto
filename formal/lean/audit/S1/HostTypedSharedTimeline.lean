import HostTypedSharedRegistry

/-! The registration desk has no gaps. Any lookup obtained at one
    finite prefix is still available after an arbitrary extension,
    including schedules containing further constructors. -/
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
namespace SharedFrames

variable {p : Schema.Program} {worker caller : Raw.Budget} {b : Raw.Budget} {q v w u z : Mutex.Start} {f : Func}
    {n i j tag level minimum slice : Nat} {r t : Mutex.Table} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs} {o : Heap.Oracle}
variable {act : Mutex.Act} {xs : List Nat} {c : Config} {a : HostBox.Request emptyObs}


open Offset.Alone

def Timeline {obs : Machine.Obs} (d : Driver obs) (x : Node obs) :=
  ∀ r, Tasks.Reachable d (Tasks.initial 10 x) (.running r) →
    Dense r.cells ∧ ∀ t, Tasks.Reachable d (.running r) (.running t) →
      Retains r.cells t.cells

theorem extension (add : m.wrap 3 = AtomicWords.add)
    (actions : ∀ v, ListenerFrames.Good p v (m.dispatch v)) (init : Dense r.cells)
    (run : Tasks.Reachable m (.running r) (.running t)) :
    Dense t.cells ∧ Retains r.cells t.cells := by
  generalize finish : Tasks.State.running t = out at run
  induction run generalizing t with
  | refl => cases finish; exact ⟨init,Retains.refl _⟩
  | step _ step ih =>
    cases finish
    cases step with
    | schedule live go =>
      obtain ⟨prior,old⟩ := ih rfl
      obtain ⟨now,next⟩ := fire add (actions _) prior go
      exact ⟨now,old.trans next⟩

theorem timeline (ok : ListenerFrames.check p = true) :
    Timeline (Workers.Frames.system p service level minimum slice worker caller o) q := by
  let m := Workers.Frames.system p service level minimum slice worker caller o
  have actions : ∀ v, ListenerFrames.Good p v (m.dispatch v) :=
    fun _ => ListenerFrames.source ok
  have empty : Dense Tasks.Table.empty :=
    ⟨Tasks.Table.valid_empty _, fun _ pos lt => False.elim ((Nat.not_lt.mpr pos) lt)⟩
  intro r ran
  have dense := (extension (r := freshTable q) rfl actions empty ran).1
  exact ⟨dense,fun _ later => (extension rfl actions dense later).2⟩

variable {obs : Machine.Obs} {d : Driver obs} {x : Node obs} {before after : Pool obs}

theorem Timeline.lookup (h : Timeline d x)
    (run : Tasks.Reachable d (Tasks.initial 10 x) (.running before))
    (suffix : Tasks.Reachable d (.running before) (.running after))
    (pos : 0 < i) (lt : i < before.cells.next) :
    ∃ kind tag old value, before.cells.read i = some ⟨kind,tag,old⟩ ∧
      after.cells.read i = some ⟨kind,tag,value⟩ := by
  obtain ⟨dense,kept⟩ := h _ run
  obtain ⟨⟨kind,tag,old⟩,hit⟩ := dense.2 i pos lt
  obtain ⟨value,still⟩ := (kept _ suffix).2 _ _ _ _ hit
  exact ⟨kind,tag,old,value,hit,still⟩

theorem Timeline.noRemoval {v : Node obs} {kind : Tasks.Kind}
    {k : Raw.Full.Value → Node obs} {old : Raw.Full.Value} {ty : Nat}
    (h : Timeline d x) (run : Tasks.Reachable d (Tasks.initial 10 x) (.running before))
    (live : before.tasks.read i = some (.live tag v))
    (found : before.cells.read j = some ⟨kind,ty,old⟩) :
    d.dispatch v ≠ .intoInner j kind ty k := by
  intro detach
  let u := (before.resume i tag (k old)).replaceCell j none
  have turn : Tasks.Reachable d (.running before) (.running u) :=
    .step .refl (.schedule live (by rw [detach]; exact .intoInner found))
  obtain ⟨_,bad⟩ := ((h _ run).2 _ turn).2 _ _ _ _ found
  simp [u,Tasks.Pool.replaceCell,Tasks.Table.put] at bad

#print axioms extension
#print axioms timeline
#print axioms Timeline.lookup
#print axioms Timeline.noRemoval
end SharedFrames
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
