import FlowGeneral

/-! Recursive word calls use a scalar measure of immutable parameters.
Entry requirements and descent both see only the pre-call facts. -/
namespace Makoto.S1.Bridge.Extended
open Emit Total

private def descent (before after : Term) : Term :=
  .and (.le (.int 0) before) (.lt after before)

-- Invoke the existing value-call rule using just this callee. It
-- emits the preconditions and allocates the result and destination.
-- The termination goal follows the preconditions in site order. Its
-- binders and hypotheses must come from the original path.
def selfCall (f : Proc) (p : Cursor) (site dst : Nat) (args : List Arg) : Option Cursor := do
  let m ← f.rank
  guard (readsArgs f.arity m)
  let before ← expr p.path.vars none m
  let xs ← args.mapM (argument p.path)
  let after ← expr (fun i => xs[i]?) none m
  let q ← invoke [.proc f] f p site dst 0 args
  let proof := (Cursor.mk p.path q.supply).raise f site "termination" (descent before after)
  return ⟨q.path,proof.supply⟩

variable {ds : Table} {id site dst : Nat} {f : Proc} {p out : Cursor}
    {args : List Arg} {s old : State} {ρ : Env}

private theorem parts (done : selfCall f p site dst args = some out) :
    ∃ m before xs after q, f.rank = some m ∧ readsArgs f.arity m = true ∧
      expr p.path.vars none m = some before ∧ args.mapM (argument p.path) = some xs ∧
      expr (fun i => xs[i]?) none m = some after ∧
      invoke [.proc f] f p site dst 0 args = some q ∧ out.path = q.path ∧
      out.supply =
        ((Cursor.mk p.path q.supply).raise f site "termination" (descent before after)).supply := by
  simp only [selfCall,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at done
  obtain ⟨m,rank,_,bound,before,prior,xs,pos,after,arg,q,step,rfl⟩ := done
  exact ⟨m,before,xs,after,q,rank,by simpa [guard] using bound,prior,pos,arg,step,rfl,rfl⟩

private theorem obligations {q : Cursor} {before after : Term}
    (raised : out.supply =
      ((Cursor.mk p.path q.supply).raise f site "termination" (descent before after)).supply)
    (ok : Proved out.supply) :
    Proved q.supply ∧ ∀ σ, Fits p.path.decls σ → Holds p.path.facts σ →
      0 ≤ before.val σ ∧ after.val σ < before.val σ := by
  simp only [raised,Proved,Cursor.raise,List.map_append,List.map_cons,List.map_nil] at ok
  refine ⟨fun _ mem => ok _ (List.mem_append_left _ mem),?_⟩
  intro σ fit facts
  have decrease := ok _ (List.mem_append_right _ List.mem_cons_self) σ fit facts
  simpa [descent,Term.holds,Term.val] using decrease

theorem self_prior (done : selfCall f p site dst args = some out) (ok : Proved out.supply) :
    Proved p.supply := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,step,_,raised⟩ := parts done
  exact invoke_prior step (obligations raised ok).1

theorem self_scoped (done : selfCall f p site dst args = some out) (sc : Scoped p.path) :
    p.path.decls <+: out.path.decls ∧ Scoped out.path := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,step,path,_⟩ := parts done
  rw [path]
  exact invoke_scoped step sc

theorem self_descent (done : selfCall f p site dst args = some out) (ok : Proved out.supply)
    (typed : Typed f s) (same : Same f old s) (real : Realizes p.path s ρ)
    (ready : callOK f s dst args) :
    callHeight f (actual s args) < callHeight f old := by
  obtain ⟨m,before,xs,after,_,rank,bound,prior,pos,arg,_,_,raised⟩ := parts done
  have entry := (expr_sound (v := none) (typed.actual real) (by simp) prior).2.trans
    (argument_snapshot none same bound).2
  have words : ∀ a ∈ args, wf (read s a) := fun a mem => (ready.2 a mem).2.2
  have call := (expr_sound (v := none) (arguments_sound real words pos) (by simp) arg).2
  have decrease := (obligations raised ok).2 ρ real.1 real.2.1
  rw [entry,call] at decrease
  simp only [callHeight,rank,descent_iff]
  exact decrease

theorem self_triple (member : ds[id]? = some (.proc f)) (dest : f.arity ≤ dst)
    (words : ∀ a ∈ args, WordArg f a)
    (done : selfCall f p site dst args = some out) (ok : Proved out.supply)
    (scope : Scoped p.path) (typed : Typed f s)
    (same : Same f old s) (real : Realizes p.path s ρ)
    (ih : ∀ t, pre f t → callHeight f t < callHeight f old →
        Triple ds (code ds id f f.body) t (returns (function ds id f) t)) :
    Triple ds (code ds id f (.call site dst id args)) s (Output f old p.path ρ (some out.path)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,step,path,raised⟩ := parts done
  have localEntry : ([Item.proc f] : Table)[0]? = some (.proc f) := rfl
  obtain ⟨ready,len,adm,_,after⟩ :=
    invoke_typed localEntry step (obligations raised ok).1 real scope typed words
  have smaller := self_descent done ok typed same real ready
  apply Total.call member ready len adm (ih _ adm smaller)
  intro v result
  obtain ⟨updated,σ,ext,reached⟩ := after v result
  exact ⟨updated,same.set dest,_,σ,congrArg some path,reached,ext⟩

namespace RecursionControls

private def exampleProc : Proc :=
  ⟨"rec", [⟨.source "x" 0,false⟩,⟨.source "n" 0,false⟩,⟨.temp 0,false⟩], 2,
   [.binary .gt (.reg 0) (.num 0)], [.binary .eq .result (.reg 0)], .ret 0 (.reg 0),some (.reg 1)⟩

private def input : Cursor :=
  { path := {
      vars := fun i => if i < 2 then some (.var i) else none
      decls := [("x0_x",.int),("x0_n",.int)]
      facts := [.gt (.var 1) (.int 0)] } }

-- Only the second formal decreases. Both obligations must precede
-- and be independent of any facts learned from the recursive result.
private def expected (x n : Term) : List Goal :=
  [⟨"rec#s7.precondition.1","precondition",input.path.decls,input.path.facts,
     .gt x (.int 0)⟩,
   ⟨"rec#s7.termination.1","termination",input.path.decls,input.path.facts,
     .and (.le (.int 0) (.var 1)) (.lt n (.var 1))⟩]

theorem second_formal : ∃ u, selfCall exampleProc input 7 2 [.num 1,.num 0] = some u ∧
    u.supply.raised.map Prod.snd = expected (.int 1) (.int 0) ∧ Proved u.supply := by
  refine ⟨_,rfl,rfl,?_⟩
  change Valid (expected (.int 1) (.int 0))
  unfold expected input
  flow_valid

theorem unchanged : ∃ u, selfCall exampleProc input 7 2 [.num 1,.reg 1] = some u ∧
    ¬ Proved u.supply := by
  refine ⟨_,rfl,?_⟩
  change ¬ Valid (expected (.int 1) (.var 1))
  intro valid
  have bad : (0 : Int) = 1 :=
    valid _ (List.mem_cons_of_mem _ List.mem_cons_self) (fun _ => 1) trivial
      (by simp [Holds,input,Term.holds,Term.val])
  contradiction

theorem bad_precondition : ∃ u, selfCall exampleProc input 7 2 [.num 0,.num 0] = some u ∧
    ¬ Proved u.supply := by
  refine ⟨_,rfl,?_⟩
  change ¬ Valid (expected (.int 0) (.int 0))
  intro valid
  have bad : (0 : Int) = 1 :=
    valid _ List.mem_cons_self (fun _ => 1) trivial (by simp [Holds,input,Term.holds,Term.val])
  contradiction

theorem reject_bad_ranks :
    selfCall {exampleProc with rank := none} input 7 2 [.num 1,.num 0] = none ∧
    selfCall {exampleProc with rank := some (.reg 2)} input 7 2 [.num 1,.num 0] = none ∧
    selfCall {exampleProc with rank := some .result} input 7 2 [.num 1,.num 0] = none :=
  ⟨rfl,rfl,rfl⟩

private def shifted : Proc :=
  { exampleProc with rank := some (.binary .sub (.reg 1) (.num 1)) }

theorem negative_last_step :
    callHeight shifted (initial [1,1]) = 1 ∧ callHeight shifted (initial [1,0]) = 0 ∧
    ∃ u, selfCall shifted input 7 2 [.num 1,.num 0] = some u ∧ Proved u.supply := by
  refine ⟨rfl,rfl,_,rfl,?_⟩
  change Valid [
    ⟨"rec#s7.precondition.1","precondition",input.path.decls,input.path.facts,
      .gt (.int 1) (.int 0)⟩,
    ⟨"rec#s7.termination.1","termination",input.path.decls,input.path.facts,
      .and (.le (.int 0) (.sub (.var 1) (.int 1)))
        (.lt (.sub (.int 0) (.int 1)) (.sub (.var 1) (.int 1)))⟩]
  unfold input
  flow_valid

theorem reject_negative_start :
    ∃ u, selfCall {exampleProc with rank := some (.binary .sub (.reg 1) (.num 2))}
      input 7 2 [.num 1,.num 0] = some u ∧ ¬ Proved u.supply := by
  refine ⟨_,rfl,?_⟩
  change ¬ Valid [
    ⟨"rec#s7.precondition.1","precondition",input.path.decls,input.path.facts,
      .gt (.int 1) (.int 0)⟩,
    ⟨"rec#s7.termination.1","termination",input.path.decls,input.path.facts,
      .and (.le (.int 0) (.sub (.var 1) (.int 2)))
        (.lt (.sub (.int 0) (.int 2)) (.sub (.var 1) (.int 2)))⟩]
  intro valid
  have bad : (0 : Int) = 1 :=
    valid _ (List.mem_cons_of_mem _ List.mem_cons_self) (fun _ => 1) trivial
      (by simp [Holds,input,Term.holds,Term.val])
  contradiction

end RecursionControls
end Makoto.S1.Bridge.Extended
