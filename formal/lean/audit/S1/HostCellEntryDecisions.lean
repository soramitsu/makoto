import HostCellEntryTotal
import TaskSelectionBound

/-! The scheduler decisions after mixed entry reproduce every reachable
    outcome. Each legal prefix extends to a list that returns within
    the actual price of the task at handoff. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {obs : Machine.Obs} {b : Raw.Budget}
    {a : HostBox.Request obs} {o : Heap.Oracle} {q : Node obs} {n k : Nat}
    {c : Raw.Config Raw.Window} {s : HostBox.Memory obs} {bs : List UInt8} {t : Store}

namespace Dispatch
namespace Rules

open HostReserve.VC (Input actual boot)

variable {input : HostReserve.VC.Input} {inv : Contract obs} {rest : Driver obs}
  {tags : WorkerTags}

variable {rates : Nat → Nat}

open Tasks.Bound (spends ranked finishes)

open Mutex.Accept.Joined (Path prepend)
open Tasks.Bound (remaining initialCost decreases)

variable [Meaning] {x y : Phase obs}

open Tasks.Selection.Terminal (Replay exactReplay finishPrefix)

def Executable (p : Schema.Program) (a : HostBox.Request obs) (f : Func)
    (rest : Driver obs) (rates : Nat → Nat) (q : Node obs) : Prop :=
  let m := machine p a.budget a.oracle rest
  let init : PoolState obs := Tasks.initial a.fid q
  ∃ c t, Opening p a q f c t ∧
    (∀ out, Reach p f a rest (origin a f c t) (.jobs out) ↔
      ∃ ds, Replay m init ds out) ∧
    ∀ ds out, Replay m init ds out →
      (∀ why, out ≠ .fault why) ∧
      (∀ v, out = .exit v → ∀ store, Promises p f a.args store v) ∧
      ∃ tail v, ds.length + tail.length ≤ price a.budget rates q ∧
        Replay m out tail (.exit v) ∧ Replay m init (ds ++ tail) (.exit v) ∧
        ∀ store, Promises p f a.args store v

theorem executable (dec : Raw.decodeAll bs = some p)
    (checked : Goals p input f false inv rest tags)
    (cost : Remaining p input.budget inv rest rates)
    (rs : Machine.Tape obs) (hit : read bs (actual input o rs) = .handoff q) :
    Executable p (actual input o rs) f rest rates q := by
  have good := (mixed dec checked).2 o rs
  dsimp only at good
  rw [hit] at good
  obtain ⟨c,t,h,_,_,tasks,_⟩ := good
  have cheap : Downs p (actual input o rs) inv rest rates := rankedCalls checked.localSteps cost
  have final := Tasks.Bound.terminates (R := permits p tags)
    (root := input.fid) (q := q) cheap (fun out reached =>
      ⟨(tasks out reached).1,(tasks out reached).2.1⟩)
  refine ⟨c,t,h,fun _ => h.exactTasks.trans exactReplay,?_⟩
  intro ds out path
  obtain ⟨_,_,noFault,exit⟩ := tasks out (exactReplay.mpr ⟨ds,path⟩)
  obtain ⟨tail,v,le,short,whole,result⟩ := finishPrefix final path
  exact ⟨noFault,exit,tail,v,le,short,whole,checked.exit v result⟩

#print axioms executable

end Rules

end Dispatch

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
