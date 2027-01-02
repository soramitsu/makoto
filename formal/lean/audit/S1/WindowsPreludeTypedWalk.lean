import WindowsPausesGoals

/-! Record the exact control answers while executing the ordinary
    instructions before the spawn. The caller is alone, so every
    answer advances its own cursor on every scheduler seed. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Prelude
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def walk (p : Schema.Program) (f : Func) (b : Raw.Budget) :
    Nat → Raw.Config Raw.Window → Calls.State →
      Option (Tape × Raw.Config Raw.Window × Calls.State)
  | 0,cfg,s => some ([],cfg,s)
  | i+1,cfg,s => do
    let .ok d := effectAt Raw.machine Calls.engine p f s cfg.live.stack | none
    let e := Raw.step Raw.machine p b d.advice cfg
    guard (Calls.shape p d.data && decide (e.status = .running ∧ d.result = none))
    let (xs,last,t) ← walk p f b i e.state d.data
    return (encode unit d.advice :: xs,last,t)

variable {p : Schema.Program} {b : Raw.Budget} {f : Func} {n : Nat} {early : Tape}
    {start cfg : Raw.Config Raw.Window} {s t : Calls.State}

theorem walked (ok : walk p f b n start s = some (early,cfg,t)) :
    early.length = n ∧ Raw.Full.Live Raw.machine Calls.engine p f b n start s cfg t ∧
    ∀ seed code, run Raw.machine p b code (solo seed start) early = solo seed cfg := by
  induction n generalizing start s early with
  | zero =>
    simp only [walk,Option.some.injEq,Prod.mk.injEq] at ok
    obtain ⟨rfl,rfl,rfl⟩ := ok
    exact ⟨rfl,.here _ _,fun _ _ => rfl⟩
  | succ n ih =>
    rw [walk] at ok
    split at ok <;> try contradiction
    rename_i d effect
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
      Bool.and_eq_true,decide_eq_true_eq,Prod.exists,Option.pure_def,Option.some.injEq,
      Prod.mk.injEq] at ok
    obtain ⟨_,⟨shape,step,result⟩,xs,_,_,more,rfl,rfl,rfl⟩ := ok
    obtain ⟨length,path,replay⟩ := ih more
    refine ⟨by simp [length],.more ⟨effect,shape,step,result⟩ path,?_⟩
    intro seed code
    obtain ⟨alone,quiet⟩ := noSwitch (cfg := start) Calls.lawful effect
    have one := running (cur := Raw.machine) (b := b) code seed unit
      (plain _ _ _ start s d effect) alone quiet rfl step
    simp only [run,List.foldl_cons,one]
    exact replay seed code

#print axioms walked
end Makoto.S1.Cooperative.Network.Typed.Fork.Prelude
