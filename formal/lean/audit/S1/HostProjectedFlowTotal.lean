import HostProjectedFlowCover

/-! Combine the static invariant and finite branching certificate.
    The horizon bounds the full history, including uncharged control
    moves, while the tick budget is checked at charged sites only. -/
namespace Makoto.S1.HostReserve.Projected.Flow
open Schema Raw Full HostLive HostBox StaticBox
open StaticBox.Lap.Nested
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {st u v w inv back : Static.St}
    {op : StmtKind} {site tick depth n : Nat} {loc : Schema.Span} {post : Option Static.St}
    {xs ys code : Block} {cond : Schema.Operand} {l : Raw.Loop}
variable {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs}
    {k : Spine Window} {x y : Window} {c : Config Window} {first : Bool}

theorem total (decl : Calls.declared p f = true) (ready : Ready p f a c m)
    (stock : n ≤ m.stock.length) (checked : cover obs p f a.budget n c m = true) :
    ∃ ans, drive machine (engine obs a.oracle) p f a.budget n c m = .success ans ∧
      ans.history.length ≤ n ∧ Static.Has p false f.ret ans.value := by
  induction n generalizing c m with
  | zero => contradiction
  | succ n ih =>
    obtain ⟨paid,d,hit,later⟩ := covered ready checked
    cases progress decl ready paid (by omega) with
    | fault _ bad => rw [bad] at hit; contradiction
    | go step after =>
      have used := budget (Live.more step (.here _ _))
      rw [step.1] at hit
      cases hit
      obtain ⟨ans,driveTail,bound,typed⟩ := ih after (by omega) (later step.2.2.2)
      refine ⟨{ans with choices := d.advice :: ans.choices, history := d.data :: ans.history},?_,?_,typed⟩
      · rw [drive]
        simp only [paid,Bool.false_eq_true,if_false,step.1,step.2.1,if_true,
          step.2.2.1,step.2.2.2,driveTail,Full.Outcome.before]
      exact Nat.succ_le_succ bound
    | @done z v event shape returned final typed =>
      have well : (engine obs a.oracle).shape p f z = true := shape
      have good : (engine obs a.oracle).finish p f z v = true := final
      refine ⟨⟨(Raw.step machine p a.budget {} c).state,z,v,[{}],[z]⟩,?_,Nat.succ_le_succ (Nat.zero_le n),typed⟩
      rw [drive]
      simp only [paid,Bool.false_eq_true,if_false,event,well,if_true,returned,good]

#print axioms total
end Makoto.S1.HostReserve.Projected.Flow
