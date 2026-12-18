import FlowModel

/-! Total correctness for the loop accepted by the symbolic executor.
The strengthened invariant remembers actual back-edges so every head
can use the same cut and the entry history. The observation in the
executable code still uses the declared invariant and the rank. -/
namespace Makoto.S1.Bridge.Total
open Emit

variable {ds : Table} {id site : Nat} {f : Proc} {qs : List Formula}
    {rank : Formula} {head body : Stmt} {test : Arg}

-- A generated continuation path excludes a return on that execution.
private theorem continued {p q : Path} {ρ : Env} {s old : State} {x : Flow Int}
    (out : Output f old p ρ (some q) s x) :
    x = .next ∧ Typed f s ∧ Same f old s ∧
      ∃ σ, Realizes q s σ ∧ ∀ i, i < p.decls.length → ρ i = σ i := by
  cases x with
  | next =>
    obtain ⟨typed,same,_,σ,e,real,stable⟩ := out
    cases Option.some.inj e
    exact ⟨rfl,typed,same,σ,real,stable⟩
  | ret => cases out.1
  | _ => cases out

private theorem rank_nonneg {i : Nat} {s : State}
    (ok : defined s none (.reg i)) : 0 ≤ eval s none (.reg i) := ok.2.1

theorem models_loop (legal : Static ds id f (.loop site head test qs rank body))
    (hd : Models ds id f head) (bd : Models ds id f body) :
    Models ds id f (.loop site head test qs rank body) := by
  intro p exit supply s old ρ done proved scope typed same real
  obtain ⟨testOK,⟨i,rfl⟩,_⟩ := legal
  obtain ⟨entry,fresh,assumptions,prior,h,w,value,last,z,invariants,now,
    compiled,entryOK,update,assumed,rankOK,first,firstOK,arg,second,secondOK,
    restored,rankAfter,edgeOK,exitEq⟩ := loop_goals done proved
  let top := fresh.learn assumptions
  let reached := fun t => Rounds ds id f site head test body s t ∧
    Same f old t ∧ clauses t none qs
  have start : reached s := ⟨.start,same,loop_entry typed real compiled entryOK⟩
  have enter (t : State) (atHead : reached t) :
      ∃ σ, Scoped top.path ∧ Realizes top.path t σ ∧
        ∀ k, k < p.path.decls.length → σ k = ρ k := by
    obtain ⟨sc,σ,live,stable⟩ := cut_reached
      (p := ⟨p.path,(bundle p f site "invariant_entry" entry true).supply⟩)
      scope real typed atHead.1 update
    obtain ⟨scTop,realTop⟩ :=
      loop_head (atHead.1.frame.2.2 typed) live sc assumed atHead.2.2
    exact ⟨σ,scTop,realTop,stable⟩
  have declared (t : State) (atHead : reached t) : inv qs (.reg i) t := by
    obtain ⟨σ,_,live,_⟩ := enter t atHead
    have ok := (expr_sound (v := none) ((atHead.1.frame.2.2 typed).actual live)
      (by simp) rankOK).1
    exact ⟨atHead.2.2,ok,rank_nonneg ok⟩
  refine loop start declared ?_
  intro t atHead
  obtain ⟨σ,scTop,live,history⟩ := enter t atHead
  have typeTop := atHead.1.frame.2.2 typed
  let postRound := loopPost true reached (order (.reg i)) t (Output f old p.path ρ exit)
  let checked : Post State Int := fun u x =>
    ∀ g, Run (program ds) (roundCode ds id f site head test body) t u x g → postRound u x
  refine Triple.mono_run (Q := checked) ?_ (fun _ _ h => h)
  refine seq (hd first firstOK scTop typeTop atHead.2.1 live) ?_ ?_
  · intro u result
    obtain ⟨_,ut,us,τ,ur,stable⟩ := continued result
    obtain ⟨prefixHead,scopeHead⟩ := run_scoped first scTop
    have valid := tested ut ur testOK arg
    refine choose valid ?_ ?_
    · intro yes
      have active := guarded (p := ⟨h,w⟩) (b := true) ur arg yes
      have ready := guard_scoped (p := ⟨h,w⟩) (b := true) scopeHead
        (argument_scoped scopeHead arg)
      refine Triple.mono (bd second secondOK ready ut us active) ?_
      intro v x out
      obtain ⟨rfl,vt,vs,θ,vr,kept⟩ := continued out
      have unchanged : ∀ k, k < top.path.decls.length → σ k = θ k :=
        fun k lt => (stable k lt).trans (kept k (Nat.lt_of_lt_of_le lt prefixHead.length_le))
      obtain ⟨preserved,_,bound,_,less⟩ :=
        loop_back (p := top) (back := ⟨last,z⟩) scTop live typeTop vr vt unchanged
          restored rankOK rankAfter edgeOK
      intro g run
      refine ⟨⟨atHead.1.step run rfl,vs,preserved⟩,fun _ => ?_⟩
      change (eval v none (.reg i)).toNat < (eval t none (.reg i)).toNat
      have nonneg := rank_nonneg bound
      omega
    · intro no
      have flag : read u test = 0 ∨ read u test = 1 := valid.2.2
      have inactive := guarded (p := ⟨h,w⟩) (b := false) ur arg (flag.resolve_right no)
      have prefixTop := (cut_scope update scope).1.length_le
      apply brk
      intro _ _
      exact ⟨ut,us,_,τ,exitEq,inactive,fun k lt =>
        (history k lt).symm.trans (stable k (Nat.lt_of_lt_of_le lt prefixTop))⟩
  · intro _ _ stop out
    exact (stop (continued out).1).elim

end Makoto.S1.Bridge.Total
