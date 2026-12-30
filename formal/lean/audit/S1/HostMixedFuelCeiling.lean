import HostMixedRuntime

/-! A transition spends at most one tick. For fixed fuel, all step
    allowances at least as large as the fuel give the very same
    ordinary outcome, including the host world and rejection site. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Ceiling
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open HostReserve.VC (actual)
variable {o : Heap.Oracle} {req : HostBox.Request obs} {q : Node obs}
    {f : Schema.Func} {c : Raw.Config Raw.Window} {t : Store}

theorem delta {C : Type} (cur : Raw.Cursor C) (p : Schema.Program) (b : Raw.Budget)
    (a : Raw.Advice) (c : Raw.Config C) :
    let t := (Raw.step cur p b a c).state.ticks
    t = c.ticks ∨ t = c.ticks+1 := by
  simp only [Raw.step]
  cases c.live.stack with
  | nil => exact .inl rfl
  | cons h k =>
    cases h with
    | loop l phase =>
      cases phase <;> simp only [Raw.dispatch,Raw.phaseStep] <;>
        (repeat' split) <;> first | exact .inl rfl | exact .inr rfl
    | block w =>
      simp only [Raw.dispatch]
      cases cur.fetch w with
      | none => exact .inl rfl
      | some pair =>
        obtain ⟨stmt,next⟩ := pair
        simp only [Raw.fetch]
        split
        · exact .inl rfl
        split
        · exact .inr rfl
        exact .inr (Raw.actionCost _ _ _ _).2

theorem stable {C S V E : Type} {cur : Raw.Cursor C} {eng : Engine S V E}
    {small : Raw.Budget} {s : S} {z : Raw.Config C}
    (le : small.steps ≤ b.steps) (depth : small.depth = b.depth)
    (room : z.ticks + n ≤ small.steps) :
    drive cur eng p f small n z s = drive cur eng p f b n z s := by
  induction n generalizing z s with
  | zero => rfl
  | succ n ih =>
    have free : spent cur small z = false := by
      have early : z.ticks < small.steps := by omega
      unfold spent
      split <;> simp [early]
    simp only [drive,free,StepBudget.available le free,Bool.false_eq_true,if_false]
    cases effectAt cur eng p f s z.live.stack with
    | error => rfl
    | ok d =>
      simp only [StepBudget.same le depth free]
      cases eng.shape p f d.data <;> simp only [ite_true,Bool.false_eq_true,ite_false]
      cases (Raw.step cur p b d.advice z).status <;> cases d.result <;> try rfl
      have elapsed := delta cur p b d.advice z
      have paid : (Raw.step cur p b d.advice z).state.ticks + n ≤ small.steps := by
        dsimp only at elapsed
        omega
      rw [ih (s := d.data) paid]

theorem initial (hit : Raw.beginAt Raw.machine p req.fid = some c) : c.ticks = 0 := by
  simp only [Raw.beginAt,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at hit
  obtain ⟨_,_,_,_,rfl⟩ := hit
  rfl


#print axioms delta
#print axioms stable
#print axioms initial
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Ceiling
