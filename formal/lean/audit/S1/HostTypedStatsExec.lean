import HostTypedStatsStep

/-! Existing execution proofs for elementary writes and selected
    branches give a postcondition on any successful host run, without
    a minimum step count or access to the complete result in advance. -/
namespace Makoto.S1.EchoLock.Record.RequestRun
open Schema Raw Raw.Full HostLive
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {fp gp : Spans} {s t : Store}
  {r x y : Int} {v : V} {b : Raw.Budget} {n ticks room : Nat}
  {obs : Machine.Obs} {a : HostBox.Request obs} {stock : List Nat}
  {c d : C} {u w : State} {adv : Raw.Advice}
  {up : Raw.Frame Raw.Block} {k : K} {caller : Calls.Act}

theorem simple {stmt : Stmt} {tail : Raw.Block} (fn : p.fns[16]? = some g)
    (op : direct stmt.kind ∨ ∃ test yes no, stmt.kind = .If test yes no)
    (did : Calls.inside g s stmt.kind = .ok {data := t,advice := adv}) :
    effectAt source (HostReserve.engine obs a.oracle) p f (wrap a stock (memory caller room s))
      (.block (stmt::tail)::k) =
      .ok {data := wrap a stock (memory caller room t),advice := adv} := by
  have localOp : LocalOp p stmt.kind := by
    cases stmt with
    | mk kind _ _ =>
      cases kind <;> simp [direct] at op <;> exact ⟨rfl,rfl,rfl,rfl⟩
  have act : Calls.perform p (memory caller room s) stmt.kind =
      .ok {data := memory caller room t,advice := adv} := by
    have free : ((Calls.touched stmt.kind).all fun l =>
        !(memory caller room s).live.views.contains l) = true := List.all_eq_true.mpr fun _ _ => rfl
    simp only [Calls.perform,show (memory caller room s).live.fid = 16 from rfl,fn,must,free,
      require,bind,Except.bind,ite_true]
    cases stmt with
    | mk kind _ _ =>
      cases kind <;> simp [direct] at op <;>
        simp only [show (memory caller room s).live.store = s from rfl,did] <;> rfl
  exact lift (a := a) (stock := stock) f (stmt := stmt) localOp act

theorem segment {xs tail : Raw.Block} (fn : p.fns[16]? = some g) (run : Exec p g xs s t n)
    (later : ∀ j, Returns a stock p f (cursor up (.block tail::k) j) (memory caller room t) v) :
    Returns a stock p f (cursor up (.block (xs++tail)::k) ticks) (memory caller room s) v := by
  induction run generalizing ticks tail k with
  | @atom s t stmt easy did ok =>
    have plan : Raw.plan p {} stmt = .next := by
      cases stmt with
      | mk op i sp => cases op <;> first | rfl | contradiction
    refine before (adv := {}) (simple (stmt := stmt) fn (.inl easy) did) ?_ (later (ticks+1))
    intro paid
    have left : ticks + 1 ≤ a.budget.steps := by
      simp only [spent,cursor,source,uncons,List.cons_append,Option.isSome_some,
        Bool.true_and,decide_eq_false_iff_not] at paid
      omega
    simp only [cursor,List.cons_append,List.nil_append,Raw.step,dispatch,source,uncons,fetch,
      Bool.and_false,Bool.false_eq_true,ite_false,show ¬ ticks+1 > a.budget.steps by omega,plan]
    exact ⟨rfl,rfl⟩
  | @branch s t i n sp test yes no bit did typed run ih =>
    let stmt : Stmt := ⟨.If test yes no,i,sp⟩
    let branch := if bit then yes else no
    refine before (adv := {condition := bit})
      (simple (stmt := stmt) fn (.inr ⟨_,_,_,rfl⟩) did)
      (d := cursor up (.block branch::.block tail::k) (ticks+1)) ?_ ?_
    · intro paid
      have left : ticks + 1 ≤ a.budget.steps := by
        simp only [spent,cursor,source,uncons,List.cons_append,Option.isSome_some,
          Bool.true_and,decide_eq_false_iff_not] at paid
        omega
      simp only [cursor,List.cons_append,List.nil_append,Raw.step,dispatch,source,uncons,fetch,
        Bool.and_false,Bool.false_eq_true,ite_false,show ¬ ticks+1 > a.budget.steps by omega]
      cases bit <;> exact ⟨rfl,rfl⟩
    rw [← List.append_nil branch]
    refine ih ?_
    intro j
    exact before (adv := {}) rfl (fun _ => ⟨rfl,rfl⟩) (later j)
  | @append _ _ _ left right _ _ _ _ ih₁ ih₂ =>
    rw [List.append_assoc]
    exact ih₁ fun _ => ih₂ later
  | pad _ _ ih => exact ih later

#print axioms simple
#print axioms segment
end Makoto.S1.EchoLock.Record.RequestRun
