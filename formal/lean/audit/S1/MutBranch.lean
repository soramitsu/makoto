import MutEdges

/-! Reuse the value-parameter branch rule, including the case where only
one arm falls through. Each outcome also carries the caller's loan frame. -/
namespace Makoto.S1.Mutable
open Bridge Emit

variable {ds : Table} {id site : Nat} {f : Fn} {entry : Scope} {a b : Cmd}
    {test : Arg} {yes no : Extended.Engine} {p : Cursor} {l r out : Extended.Paths}

private theorem joined {s old t : State} {ρ : Env} {v : Term} {x : Flow Int} {k : Extended.Stack}
    (ctx : Context f old entry p s ρ) (sv : Within p.path.decls.length v)
    (left : Extended.Ready p.path l) (right : Extended.Ready p.path r)
    (merged : Extended.combine f.base p.path v l r = some out)
    (fits : Extended.FitsStack k p.path) (frame : Frame f old t)
    (edge : (v.val ρ = 1 ∧ Edge f old (p.learn [.eq v (.bool true)]).path ρ k l t x) ∨
      (v.val ρ = 0 ∧ Edge f old (p.learn [.eq v (.bool false)]).path ρ k r t x)) :
    Edge f old p.path ρ k out t x := by
  by_cases next : x = .next
  · subst x
    have join (σ : Env) (ext : ∀ i, i < p.path.decls.length → ρ i = σ i)
        (taken : (v.val σ = 1 ∧ ∃ q, l.normal = some q ∧ Realizes q t σ) ∨
          (v.val σ = 0 ∧ ∃ q, r.normal = some q ∧ Realizes q t σ)) :
        Edge f old p.path ρ k out t .next := by
      obtain ⟨q,τ,atQ,live,keep⟩ := Extended.combine_real merged ctx.scope sv left right
        (ctx.real.stable ctx.scope ext).2.1 frame.typed taken
      exact ⟨q,τ,atQ,live,fun i hi => (ext i hi).trans (keep i hi)⟩
    rcases edge with ⟨eq,q,σ,atQ,live,ext⟩ | ⟨eq,q,σ,atQ,live,ext⟩
    · exact join σ ext (.inl ⟨(sv.stable ext).symm.trans eq,q,atQ,live⟩)
    · exact join σ ext (.inr ⟨(sv.stable ext).symm.trans eq,q,atQ,live⟩)
  · rcases edge with ⟨_,h⟩ | ⟨_,h⟩
    · refine Edge.forward next fits (Nat.le_refl _) (fun _ _ => rfl) ?_ h
      rw [(Extended.combine_info merged).2]
      exact fun _ m => List.mem_append_left _ m
    · refine Edge.forward next fits (Nat.le_refl _) (fun _ _ => rfl) ?_ h
      rw [(Extended.combine_info merged).2]
      exact fun _ m => List.mem_append_right _ m

theorem branch_sound (legal : Total.Test f.base test)
    (left : Sound ds id f entry a yes) (right : Sound ds id f entry b no) :
    Sound ds id f entry (.branch site test a b) (Extended.branch f.base test yes no) := by
  intro k p out done
  simp only [Extended.branch,Option.bind_eq_bind,Option.bind_eq_some_iff] at done
  obtain ⟨v,arg,l,first,r,second,merged⟩ := done
  have y := left first
  have n := right second
  have recover (ok : Proved out.supply) : Proved r.supply := by
    unfold Proved at ok
    rwa [(Extended.combine_info merged).1] at ok
  refine ⟨fun ok => y.prior (n.prior (recover ok)),?_,?_⟩
  · intro scope
    have sv := argument_scoped scope arg
    exact Extended.combine_ready merged scope sv (y.ready (guard_scoped scope sv))
      (n.ready (guard_scoped (p := p) scope sv))
  intro s old ρ ok fits prior ctx
  have sv := argument_scoped ctx.scope arg
  have sy := guard_scoped (p := p) (b := true) ctx.scope sv
  have sn := guard_scoped (p := p) (b := false) ctx.scope sv
  have ready := Total.tested ctx.frame.typed ctx.real legal arg
  have value := (argument_value ctx.real arg).2
  rw [execute]
  apply Local.choose ready
  · intro hit
    have active := Total.guarded (p := p) (b := true) ctx.real arg hit
    apply (y.execute (n.prior (recover ok)) fits prior
      ⟨ctx.frame,sy,active,ctx.saved,ctx.bound⟩).mono
    rintro t x ⟨fr,frame,h⟩
    exact ⟨⟨fun i diff => Bool.or_eq_true_iff.mpr (.inl (fr.1 i diff)),fr.2⟩,frame,
      joined ctx sv (y.ready sy) (n.ready sn) merged fits frame (.inl ⟨value.trans hit,h⟩)⟩
  · intro miss
    have zero := (show read s test = 0 ∨ read s test = 1 from ready.2.2).resolve_right miss
    have active := Total.guarded (p := p) (b := false) ctx.real arg zero
    apply (n.execute (recover ok) fits prior ⟨ctx.frame,sn,active,ctx.saved,ctx.bound⟩).mono
    rintro t x ⟨fr,frame,h⟩
    exact ⟨⟨fun i diff => Bool.or_eq_true_iff.mpr (.inr (fr.1 i diff)),fr.2⟩,frame,
      joined ctx sv (y.ready sy) (n.ready sn) merged fits frame (.inr ⟨value.trans zero,h⟩)⟩

end Makoto.S1.Mutable
