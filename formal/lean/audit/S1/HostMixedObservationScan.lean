import HostMixedObservationEffects

/-! The observation change commutes with dispatch, including
    ordinary histories and the concrete handoff state. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Observation
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {bs : List UInt8}
    {b : Raw.Budget} {obs target other : Machine.Obs} {o : Heap.Oracle}
    {s : HostBox.Memory obs} {stmt : StmtKind} {c : Raw.Config Raw.Window}

def node (target : Machine.Obs) (q : Node obs) : Node target :=
  ⟨q.ctrl,memory target q.data,q.aux⟩

def raised (target : Machine.Obs) : Dispatch.Result obs → Dispatch.Result target
  | .handoff q => .handoff (node target q)
  | .ordinary (.success r) => .ordinary (.success
      {r with memory := memory target r.memory,history := r.history.map (memory target)})
  | .ordinary (.rejected e i ticks) => .ordinary (.rejected e i ticks)

theorem priorAt (target : Machine.Obs) (d : HostBox.Change obs) (out : Dispatch.Result obs) :
    Dispatch.prior (changed target d) (raised target out) = raised target (Dispatch.prior d out) := by
  cases out with
  | handoff => rfl
  | ordinary r => cases r <;> rfl

theorem boundaryAt (target : Machine.Obs) (p : Schema.Program) (b : Raw.Budget)
    (c : Raw.Config Raw.Window) (s : HostBox.Memory obs) :
    boundary p b c (memory target s) = (boundary p b c s).map (node target) := by
  unfold boundary
  have same : make p b (⟨c,memory target s,fun _ => none⟩ : Node target) =
      make p b (⟨c,s,fun _ => none⟩ : Node obs) := rfl
  simp only [same,Option.bind_eq_bind,Option.map_bind,Function.comp_def,Option.pure_def,
    Option.map_some]
  rfl

theorem evaluation (target : Machine.Obs) (ok : accepts p = true) (f : Func) (b : Raw.Budget) (o : Heap.Oracle)
    (n : Nat) (c : Raw.Config Raw.Window) (s : HostBox.Memory obs) :
    Dispatch.eval p f b o n c (memory target s) =
      raised target (Dispatch.eval p f b o n c s) := by
  induction n generalizing c s with
  | zero => rfl
  | succ n ih =>
    rw [Dispatch.eval,Dispatch.eval,effects target o ok]
    cases spent Raw.machine b c with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true,ite_false]
      cases effectAt Raw.machine (engine obs o) p f s c.live.stack with
      | error e =>
        cases e <;> try rfl
        simp only [answer,boundaryAt]
        cases boundary p b c s <;> rfl
      | ok d =>
        have shape : (engine target o).shape p f (memory target d.data) =
            (engine obs o).shape p f d.data := rfl
        have finish (v : Raw.Full.Value) : (engine target o).finish p f (memory target d.data) v =
            (engine obs o).finish p f d.data v := rfl
        simp only [answer,changed,shape,finish]
        split
        · split
          · rw [ih]
            exact priorAt target d _
          · split <;> rfl
          · rfl
        rfl

#print axioms priorAt
#print axioms boundaryAt
#print axioms evaluation
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Observation
