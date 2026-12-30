import HostMixedReaderCall

/-! Compare an already proved live prefix with arbitrary caller clocks.
    Running out of fuel before main resumes or running out of ticks
    at the next statement discharges the ordinary limit. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader
variable {p : Schema.Program} {obs : Machine.Obs} {f g : Schema.Func}
    {b u : Raw.Budget} {c z : Raw.Config Raw.Window}
    {s : Machine.Memory obs} {o : Heap.Oracle} {n k : Nat}
    {up : Calls.Nest.Parent} {m : Calls.State}
    {d : Machine.Change obs} {out : Machine.Nest.AnswerOf Raw.Window obs}

variable {req : HostBox.Request obs} {left right : HostBox.Memory obs}
    {driver : Driver obs}

theorem prior (change : HostBox.Change obs) (result : Dispatch.Result obs) :
    Runtime p req driver (Dispatch.prior change result) ↔ Runtime p req driver result := by
  cases result with
  | ordinary answer => cases answer <;> exact Iff.rfl
  | handoff q => exact Iff.rfl

theorem resume (path : Live Raw.machine (engine obs o) p f b k c left z right)
    (depth : u.depth = b.depth)
    (next : u.steps ≤ z.ticks → spent Raw.machine u z = true) :
    Runtime p req driver (Dispatch.eval p f u o n c left) ↔
    (k < n → z.ticks < u.steps →
      Runtime p req driver (Dispatch.eval p f u o (n-k) z right)) := by
  induction path generalizing n with
  | here z mem =>
    constructor
    · exact fun h _ _ => h
    intro h
    cases n with
    | zero => rfl
    | succ n =>
      by_cases early : z.ticks < u.steps
      · exact h (Nat.zero_lt_succ n) early
      rw [Dispatch.eval,if_pos (next (Nat.le_of_not_lt early))]
      rfl
  | @more k c z left right d go tail ih =>
    cases n with
    | zero => exact ⟨fun _ bad => by contradiction,fun _ => rfl⟩
    | succ n =>
      rw [Dispatch.eval]
      cases room : spent Raw.machine u c with
      | true =>
        refine ⟨fun _ _ early => ?_,fun _ => rfl⟩
        have enough := Nat.lt_of_le_of_lt
          (Nat.le_trans (Sequence.later _) (beforeEnd tail)) early
        unfold spent at room
        split at room <;> simp [Nat.not_le.mpr enough] at room
      | false =>
        have eq : Raw.step Raw.machine p u d.advice c =
            Raw.step Raw.machine p b d.advice c := by
          rcases Nat.le_total u.steps b.steps with le|le
          · exact StepBudget.same le depth room
          · exact (StepBudget.same le depth.symm (unspent (.inl go.2.2.1))).symm
        obtain ⟨ran,shape,running,result⟩ := go
        simp only [Bool.false_eq_true,ite_false,ran,shape,ite_true,eq,running,result,prior,
          Nat.succ_lt_succ_iff,Nat.succ_sub_succ_eq_sub]
        exact ih next

def continued (f : Schema.Func) :=
  f.body.any (fun xs => decide (1 < xs.length))

theorem waitingStmt {i ticks : Nat} {span : Span} {rest : Raw.Block}
    (body : f.body = some (⟨launch,i,span⟩ :: rest)) (next : continued f = true)
    (late : u.steps ≤ (Raw.Nesting.resume (saved i span rest) ticks).ticks) :
    spent Raw.machine u (Raw.Nesting.resume (saved i span rest) ticks) = true := by
  cases rest with
  | nil => simp [continued,body] at next
  | cons stmt tail =>
    change (true && decide (u.steps ≤ (Raw.Nesting.resume (saved i span (stmt :: tail)) ticks).ticks)) = true
    simp [late]

#print axioms prior
#print axioms resume
#print axioms waitingStmt
end Reader
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
