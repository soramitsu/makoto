import HostMixedCursorEffects

/-! The entire entry traversal uses one choice of allocation origin.
    Preserve the history of every successful ordinary result as well as
    the failed site, consumed ticks or transferred task state. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


variable {k : Nat} {o : Heap.Oracle} {s : HostBox.Memory obs}
  {stmt : StmtKind} {c : Raw.Config Raw.Window}

def raised (k : Nat) : Dispatch.Result obs → Dispatch.Result obs
  | .handoff q => .handoff (add k q)
  | .ordinary (.success r) => .ordinary (.success
      {r with memory := memory k r.memory,history := r.history.map (memory k)})
  | .ordinary (.rejected e i ticks) => .ordinary (.rejected e i ticks)

theorem priorAt (k : Nat) (d : HostBox.Change obs) (out : Dispatch.Result obs) :
    Dispatch.prior (changed k d) (raised k out) = raised k (Dispatch.prior d out) := by
  cases out with
  | handoff => rfl
  | ordinary r => cases r <;> rfl

theorem boundaryAt (k : Nat) (p : Schema.Program) (b : Raw.Budget)
    (c : Raw.Config Raw.Window) (s : HostBox.Memory obs) :
    boundary p b c (memory k s) = (boundary p b c s).map (add k) := by
  unfold boundary
  have same : make p b (⟨c,memory k s,fun _ => none⟩ : Node obs) =
      make p b (⟨c,s,fun _ => none⟩ : Node obs) := rfl
  simp only [same,Option.bind_eq_bind,Option.map_bind,Function.comp_def,Option.pure_def,
    Option.map_some]
  rfl

theorem evaluation (k : Nat) (p : Schema.Program) (f : Func) (b : Raw.Budget) (o : Heap.Oracle)
    (n : Nat) (c : Raw.Config Raw.Window) (s : HostBox.Memory obs) :
    Dispatch.eval p f b o n c (memory k s) =
      raised k (Dispatch.eval p f b (rebaseOracle k o) n c s) := by
  induction n generalizing c s with
  | zero => rfl
  | succ n ih =>
    rw [Dispatch.eval,Dispatch.eval,effects]
    cases spent Raw.machine b c with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true,ite_false]
      cases effectAt Raw.machine (engine obs (rebaseOracle k o)) p f s c.live.stack with
      | error e =>
        cases e <;> try rfl
        simp only [answer,boundaryAt]
        cases boundary p b c s <;> rfl
      | ok d =>
        have shape : (engine obs o).shape p f (memory k d.data) =
            (engine obs (rebaseOracle k o)).shape p f d.data := rfl
        have finish (v : Raw.Full.Value) : (engine obs o).finish p f (memory k d.data) v =
            (engine obs (rebaseOracle k o)).finish p f d.data v := rfl
        simp only [answer,changed,shape,finish]
        split
        · split
          · rw [ih]
            exact priorAt k d _
          · split <;> rfl
          · rfl
        rfl


#print axioms priorAt
#print axioms boundaryAt
#print axioms evaluation
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset
