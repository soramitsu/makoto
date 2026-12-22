import OpenLoansPaths

/-! Recover the actual path condition at each visited sequence and
branch. Neither arm can borrow facts introduced only on the other. -/
namespace Makoto.S1.Mutable.OpenLoans
open Bridge Emit Owned
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Extended (FitsStack)
variable {ds : Table} {id site : Nat} {f : Fn} {old s t : State} {a b : Cmd}
    {entry : Scope} {p : Cursor} {r : Extended.Paths} {ρ : Env}
    {k : Extended.Stack} {q : Arg}

theorem observed {x : Flow Int}
    (atFn : ds[id]? = some (.proc f)) (prior : Earlier ds id old)
    (generated : run ds id f entry a k p = some r) (valid : Proved r.supply)
    (stack : FitsStack k p.path) (ctx : Context f old entry p s ρ)
    (prefixRun : Runs ds id f a s t x) (complete : x ≠ .cut) :
    Result f old p.path ρ k r a.mark s t x := by
  obtain ⟨g,ran⟩ := prefixRun
  have checked := (run_sound atFn a generated).execute valid stack prior ctx
  exact (checked.2 _ _ g ran).2.resolve_left complete

theorem seq (atFn : ds[id]? = some (.proc f)) (prior : Earlier ds id old)
    (live : Live ds id f old (.seq a b) s) :
    Live ds id f old a s ∧ ∀ t, Runs ds id f a s t .next → Live ds id f old b t := by
  obtain ⟨entry,k,p,out,ρ,generated,valid,stack,ctx⟩ := live
  simp only [run,Extended.sequence,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at generated
  obtain ⟨l,left,z,atZ,r,right,rfl⟩ := generated
  have ok := (run_sound atFn b right).prior valid
  refine ⟨⟨_,_,_,_,_,left,ok,stack,ctx⟩,?_⟩
  intro t ran
  obtain ⟨_,frame,w,σ,here,seen,same⟩ :=
    observed atFn prior left ok stack ctx ran (by simp)
  cases Option.some.inj (here.symm.trans atZ)
  obtain ⟨before,scope⟩ := ((run_sound atFn a left).ready ctx.scope).1 _ atZ
  have fit : FitsStack k z := fun _ m y h => (stack _ m y h).mono before.length_le
  exact ⟨_,_,_,_,σ,right,valid,fit,ctx.advance frame scope seen before.length_le same⟩

theorem unwrap {ok : Bool} {e : Extended.Engine} (done : Extended.checked ok e k p = some r) :
    ok = true ∧ e k p = some r := by
  cases ok
  · contradiction
  · exact ⟨rfl,done⟩

theorem branch (atFn : ds[id]? = some (.proc f))
    (live : Live ds id f old (.branch site q a b) s) :
    (read s q = 1 → Live ds id f old a s) ∧ (read s q ≠ 1 → Live ds id f old b s) := by
  obtain ⟨entry,k,p,out,ρ,generated,valid,stack,ctx⟩ := live
  rw [run] at generated
  obtain ⟨legal,done⟩ := unwrap generated
  simp only [Extended.branch,Option.bind_eq_bind,Option.bind_eq_some_iff] at done
  obtain ⟨v,arg,l,left,r,right,merged⟩ := done
  have ready := Total.tested ctx.frame.typed ctx.real (beq_iff_eq.mp legal) arg
  have ok : Proved r.supply := by
    unfold Proved at valid
    rwa [(Extended.combine_info merged).1] at valid
  constructor
  · intro yes
    exact ⟨_,_,_,_,_,left,(run_sound atFn b right).prior ok,stack,
      guard_context (flag := true) ctx arg yes⟩
  · intro no
    have zero := (show read s q = 0 ∨ read s q = 1 from ready.2.2).resolve_right no
    have other := guard_context (flag := false) ctx arg zero
    exact ⟨_,_,_,_,_,right,ok,stack,other.frame,other.scope,other.real,other.saved,other.bound⟩

#print axioms observed
#print axioms seq
#print axioms unwrap
#print axioms branch
end Makoto.S1.Mutable.OpenLoans
