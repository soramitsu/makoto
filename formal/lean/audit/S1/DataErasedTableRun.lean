import DataErasedTableControl

/-! The projected program and the real call stack have matching
    transcripts even through nested calls, returns and budget limits. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

variable {c z : Config Window}

theorem effectEq (p : Program) (f : Func) (s : Calls.State) (k : Spine Window) :
    effectAt machine Calls.engine (table p) (layout f) s k =
    effectAt machine Calls.engine p f s k := by
  cases k with
  | nil => rfl
  | cons x k =>
    cases x with
    | loop l ph first => cases ph <;> rfl
    | block w =>
      simp only [effectAt,Calls.engine,performed]

theorem shaped (p : Program) (f : Func) :
    Calls.engine.shape (table p) (layout f) = Calls.engine.shape p f := shapeEq p

theorem finished (p : Program) (f : Func) :
    Calls.engine.finish (table p) (layout f) = Calls.engine.finish p f := finishEq p

theorem pairedTable (h : Linked c z) (p : Program) (f : Func) (s : Calls.State)
    (b : Budget) (n : Nat) :
    Transcript (drive machine Calls.engine p f b n c s) (drive machine Calls.engine (table p) (layout f) b n z s) := by
  induction n generalizing c z s with
  | zero =>
    obtain ⟨_,ticks,stack⟩ := timing h b
    simp only [drive,(reply calls stack p f s).2,ticks]
    exact .rejected _ _ _
  | succ n ih =>
    obtain ⟨spent',ticks,stack⟩ := timing h b
    obtain ⟨eff,site⟩ := reply calls stack p f s
    simp only [drive,spent',ticks,site,effectEq p f,eff,shaped p f,finished p f]
    split
    · exact .rejected _ _ _
    cases result : effectAt machine Calls.engine p f s c.live.stack with
    | error => exact .rejected _ _ _
    | ok d =>
      dsimp only
      have linked := nextTable h p b d.advice
      generalize step machine p b d.advice c = x at linked ⊢
      generalize step machine (table p) b d.advice z = y at linked ⊢
      cases linked with
      | @link c' z' mark status state =>
        split
        · cases status <;> cases d.result <;> first
            | exact .rejected _ _ _
            | exact before (ih state _) d
            | dsimp only; split <;> first | exact .returned state | exact .rejected _ _ _
        · exact .rejected _ _ _


theorem entry (p : Program) (i : Nat) (args : List Value) (b : Budget) (n : Nat)
    (input : Calls.Oracle) :
    Transcript (Calls.enter p i args b n input) (Calls.enter (table p) i args b n input) := by
  simp only [Calls.enter,beginAt,indexed]
  split
  · exact .rejected _ _ _
  cases p.fns[i]? with
  | none => exact .rejected _ _ _
  | some f =>
    simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
    have body : (layout f).body = f.body.map (·.map slotOf) := rfl
    rw [body]
    cases f.body with
    | none => exact .rejected _ _ _
    | some code =>
      simp only [Option.map_some,Option.bind_some,Option.pure_def,prepareEq]
      cases Calls.prepare p f args with
      | none => exact .rejected _ _ _
      | some s => exact pairedTable (initial i code) p f (Calls.boot f i s b input) b n

#print axioms effectEq
#print axioms pairedTable
#print axioms entry
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table
