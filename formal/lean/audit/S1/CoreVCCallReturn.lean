import CoreVCCallArgs

/-! The result and the destination version are distinct fresh declarations.
Both receive the actual output. The old binders and the untouched caller
locals keep their values, even if a callee uses the same slot numbers. -/
namespace Makoto.S1.CoreVC.Calls
open Bridge Bridge.Emit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

variable {p : Cursor} {s t : State} {ρ : Env} {site dst : Nat} {g : Schema.Func}
  {name : String} {ty : Schema.IntTy} {xs post : List Term} {b : Body}
  {args : List Int} {x : Int}

theorem after_scope (sc : Scoped p.path)
    (facts : ∀ t ∈ post, Within (p.path.decls ++ [resultDecl site]).length t) :
    Scoped (resume p site dst ty name post).path := by
  let n := p.path.decls.length
  have a : Within (n+2) (reply p) := by change n < n+2; omega
  have b : Within (n+2) (fresh p) := by change n+1 < n+2; omega
  refine ⟨?_,?_⟩
  · intro t h
    simp only [resume,List.length_append,List.length_cons,List.length_nil,
      List.mem_append] at h ⊢
    rcases h with ((old | range) | learned) | last
    · exact (sc.1 _ old).mono (by omega)
    · cases List.mem_singleton.mp range
      exact ⟨⟨trivial,a⟩,a,trivial⟩
    · exact (facts _ learned).mono (by simp)
    · cases List.mem_singleton.mp last
      exact ⟨b,a⟩
  · intro j t h
    simp only [resume,List.length_append,List.length_cons,List.length_nil] at h ⊢
    split at h
    · cases h; exact b
    · exact (sc.2 _ _ h).mono (by omega)

theorem after_return (ret : b.ret = .num ty) (arity : args.length = g.params.length)
    (code : b.post.mapM (emitExpr (substPath (p.path.decls ++ [resultDecl site]) xs)
      (some (reply p))) = some post)
    (sc : Scoped p.path) (live : Realizes p.path s ρ)
    (view : Scoped (substPath p.path.decls xs))
    (mapped : Realizes (substPath p.path.decls xs) (initial args) ρ)
    (ans : Answer g b args t x) :
    ∃ σ, Realizes (resume p site dst ty name post).path (Bridge.set s dst x) σ ∧
      PrefixValues p.path ρ σ := by
  let n := p.path.decls.length
  let σ : Env := fun i => if i < n then ρ i else x
  have same : PrefixValues p.path ρ σ := fun i lt => (if_pos lt).symm
  have retVal : (reply p).val σ = x := if_neg (Nat.lt_irrefl n)
  have dest : (fresh p).val σ = x := if_neg (by omega : ¬ n + 1 < n)
  have prior := live.stable sc same
  have argValues := mapped.stable view same
  let ds := p.path.decls ++ [resultDecl site]
  have cast : Scoped (substPath ds xs) :=
    ⟨by simp [substPath],fun i u m => (view.2 i u m).mono (by simp [substPath,ds])⟩
  have result : ∀ u, some (reply p) = some u → Within ds.length u := by
    intro u eq
    cases eq
    change p.path.decls.length < ds.length
    simp [ds]
  have seen : Realizes (substPath ds xs) t σ := by
    refine ⟨Fits.appendInt prior.1 _,by simp [substPath,Holds],?_⟩
    intro i u m
    have init := argValues.2.2 i u m
    have lt : i < args.length := List.getElem?_eq_some_iff.mp init |>.choose
    exact (ans.2.2.2.2 i (arity ▸ lt)).trans init
  have learned := (contract (out := some x) cast result code).2 seen (by
    intro u h
    cases h
    exact congrArg some retVal.symm) |>.mp ans.2.2.1
  refine ⟨σ,⟨FitsAt.append prior.1 (by simp [FitsAt,resultDecl]),?_,?_⟩,same⟩
  · intro u h
    simp only [resume,List.mem_append] at h
    rcases h with ((old | range) | more) | last
    · exact prior.2.1 _ old
    · cases List.mem_singleton.mp range
      apply fits_bound.mpr
      rw [retVal,← ret]
      exact ans.2.1
    · exact learned u more
    · cases List.mem_singleton.mp last
      simp [Term.holds,Term.val,dest,retVal]
  · intro i u h
    simp only [resume] at h
    split at h
    · rename_i eq
      cases h
      rw [Bridge.set,if_pos eq,dest]
    · rename_i ne
      rw [Bridge.set,if_neg ne]
      exact prior.2.2 _ _ h

end Makoto.S1.CoreVC.Calls
