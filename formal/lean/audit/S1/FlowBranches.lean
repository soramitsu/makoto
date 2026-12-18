import FlowEdges

/-! A branch can return or jump on either arm. Only paths that reach
the next statement take part in the join. Obligations, version numbers
and exits to enclosing loops are collected from both arms in order. -/
namespace Makoto.S1.Bridge.Extended
open Emit Total

-- A single surviving arm keeps its own declarations and versions.
-- Its test becomes a fact. Later facts still carry the test as a guard.
private def survivor (p : Path) (test : Term) (q : Path) : Path :=
  { q with facts := p.facts ++ [test] ++ (q.facts.drop (p.facts.length + 1)).map (Term.imp test) }

private theorem survivor_scoped {p q : Path} {test : Term}
    (sp : Scoped p) (st : Within p.decls.length test)
    (le : p.decls <+: q.decls) (sq : Scoped q) : Scoped (survivor p test q) := by
  refine ⟨?_,sq.2⟩
  intro t m
  simp only [survivor,List.mem_append,List.mem_singleton,List.mem_map] at m
  rcases m with (old | rfl) | ⟨u,h,rfl⟩
  · exact (sp.1 t old).mono le.length_le
  · exact st.mono le.length_le
  · exact ⟨st.mono le.length_le,sq.1 u (List.mem_of_mem_drop h)⟩

private theorem survivor_real {p q : Path} {test : Term} {t : State} {σ : Env}
    (prior : Holds p.facts σ) (on : test.holds σ) (reached : Realizes q t σ) :
    Realizes (survivor p test q) t σ := by
  refine ⟨reached.1,?_,reached.2.2⟩
  intro a m
  simp only [survivor,List.mem_append,List.mem_singleton,List.mem_map] at m
  rcases m with (old | rfl) | ⟨u,h,rfl⟩
  · exact prior a old
  · exact on
  · simp [Term.holds,Term.val]
    exact fun _ => reached.2.1 u (List.mem_of_mem_drop h)

private def combine (f : Proc) (p : Path) (v : Term) (l r : Paths) : Option Paths :=
  let y := Term.eq v (.bool true)
  let n := Term.eq v (.bool false)
  let jumps := l.breaks ++ r.breaks
  match l.normal,r.normal with
  | none,none => some ⟨none,jumps,r.supply⟩
  | some a,none => some ⟨some (survivor p y a),jumps,r.supply⟩
  | none,some b => some ⟨some (survivor p n b),jumps,r.supply⟩
  | some a,some b => do
    let q ← merge f p y n ⟨a,l.supply⟩ ⟨b,r.supply⟩
    return ⟨some q.path,jumps,q.supply⟩

def branch (f : Proc) (v : Arg) (a b : Engine) : Engine := fun k p => do
  let t ← argument p.path v
  let l ← a k (p.learn [.eq t (.bool true)])
  let r ← b k ⟨(p.learn [.eq t (.bool false)]).path,l.supply⟩
  combine f p.path t l r

variable {ds : Table} {id site : Nat} {f : Proc} {p : Path} {v : Term} {l r out : Paths}

private theorem combine_info (done : combine f p v l r = some out) :
    out.supply.raised = r.supply.raised ∧ out.breaks = l.breaks ++ r.breaks := by
  cases left : l.normal <;> cases right : r.normal <;>
    simp only [combine,left,right,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at done
  all_goals first
    | subst out; exact ⟨rfl,rfl⟩
    | obtain ⟨_,merged,rfl⟩ := done; exact ⟨merge_raised merged,rfl⟩

private theorem combine_ready (done : combine f p v l r = some out)
    (scope : Scoped p) (sv : Within p.decls.length v)
    (sl : Ready p l) (sr : Ready p r) : Ready p out := by
  constructor
  · intro q normal
    cases left : l.normal <;> cases right : r.normal <;>
      simp only [combine,left,right,Option.bind_eq_bind,Option.bind_eq_some_iff,
        Option.pure_def,Option.some.injEq] at done
    · subst out; contradiction
    · subst out
      cases Option.some.inj normal
      obtain ⟨pre,sc⟩ := sr.1 _ right
      exact ⟨pre,survivor_scoped scope ⟨sv,trivial⟩ pre sc⟩
    · subst out
      cases Option.some.inj normal
      obtain ⟨pre,sc⟩ := sl.1 _ left
      exact ⟨pre,survivor_scoped scope ⟨sv,trivial⟩ pre sc⟩
    · obtain ⟨_,merged,rfl⟩ := done
      cases Option.some.inj normal
      obtain ⟨pl,ls⟩ := sl.1 _ left
      obtain ⟨pr,rs⟩ := sr.1 _ right
      exact ⟨merge_prefix merged pl,merge_scoped merged scope ls rs ⟨sv,trivial⟩ ⟨sv,trivial⟩ pl pr⟩
  · intro d q mem
    rw [(combine_info done).2] at mem
    exact (List.mem_append.mp mem).elim (sl.2 d q) (sr.2 d q)

private theorem combine_real {t : State} {σ : Env} (done : combine f p v l r = some out)
    (scope : Scoped p) (sv : Within p.decls.length v) (sl : Ready p l) (sr : Ready p r)
    (prior : Holds p.facts σ) (typed : Typed f t)
    (edge : (v.val σ = 1 ∧ ∃ q, l.normal = some q ∧ Realizes q t σ) ∨
      (v.val σ = 0 ∧ ∃ q, r.normal = some q ∧ Realizes q t σ)) :
    ∃ q τ, out.normal = some q ∧ Realizes q t τ ∧ ∀ i, i < p.decls.length → σ i = τ i := by
  cases left : l.normal <;> cases right : r.normal <;>
    simp only [combine,left,right,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at done <;>
    simp [left,right] at edge
  · subst out
    exact ⟨_,σ,rfl,survivor_real prior (by simp [Term.holds,Term.val,edge.1]) edge.2,fun _ _ => rfl⟩
  · subst out
    exact ⟨_,σ,rfl,survivor_real prior (by simp [Term.holds,Term.val,edge.1]) edge.2,fun _ _ => rfl⟩
  · obtain ⟨_,merged,rfl⟩ := done
    obtain ⟨pl,ls⟩ := sl.1 _ left
    obtain ⟨pr,rs⟩ := sr.1 _ right
    obtain ⟨_,τ,real,keep⟩ := merge_sound merged scope ls rs ⟨sv,trivial⟩ ⟨sv,trivial⟩
      pl pr prior typed (by
        rcases edge with ⟨eq,h⟩ | ⟨eq,h⟩ <;> simp [Term.holds,Term.val,eq,h])
    exact ⟨_,τ,rfl,real,fun i hi => (keep i hi).symm⟩

private theorem combine_result {k : Stack} {s t old : State} {ρ : Env}
    {c : Cursor} {x : Flow Int} (done : combine f c.path v l r = some out)
    (scope : Scoped c.path) (sv : Within c.path.decls.length v)
    (sl : Ready c.path l) (sr : Ready c.path r)
    (real : Realizes c.path s ρ) (fits : FitsStack k c.path)
    (edge : (v.val ρ = 1 ∧ Outcome f old (c.learn [.eq v (.bool true)]).path ρ k l t x) ∨
      (v.val ρ = 0 ∧ Outcome f old (c.learn [.eq v (.bool false)]).path ρ k r t x)) :
    Outcome f old c.path ρ k out t x := by
  by_cases nx : x = .next
  · subst x
    have join (σ : Env) (ext : ∀ i, i < c.path.decls.length → ρ i = σ i)
        (typed : Typed f t) (same : Same f old t)
        (taken : (v.val σ = 1 ∧ ∃ q, l.normal = some q ∧ Realizes q t σ) ∨
          (v.val σ = 0 ∧ ∃ q, r.normal = some q ∧ Realizes q t σ)) :
        Outcome f old c.path ρ k out t .next := by
      obtain ⟨q,τ,atQ,live,keep⟩ := combine_real done scope sv sl sr
        (real.stable scope ext).2.1 typed taken
      exact ⟨typed,same,q,τ,atQ,live,fun i hi => (ext i hi).trans (keep i hi)⟩
    rcases edge with ⟨eq,ty,frame,q,σ,atQ,live,ext⟩ | ⟨eq,ty,frame,q,σ,atQ,live,ext⟩
    · exact join σ ext ty frame (.inl ⟨(sv.stable ext).symm.trans eq,q,atQ,live⟩)
    · exact join σ ext ty frame (.inr ⟨(sv.stable ext).symm.trans eq,q,atQ,live⟩)
  · rcases edge with ⟨_,h⟩ | ⟨_,h⟩
    · refine forward nx fits (Nat.le_refl _) (fun _ _ => rfl) ?_ h
      rw [(combine_info done).2]
      exact fun _ m => List.mem_append_left _ m
    · refine forward nx fits (Nat.le_refl _) (fun _ _ => rfl) ?_ h
      rw [(combine_info done).2]
      exact fun _ m => List.mem_append_right _ m

theorem branch_sound {test : Arg} {a b : Stmt} {ea eb : Engine} (legal : Test f test)
    (yes : Sound ds id f a ea) (no : Sound ds id f b eb) :
    Sound ds id f (.branch site test a b) (branch f test ea eb) := by
  intro k p out done
  simp only [branch,Option.bind_eq_bind,Option.bind_eq_some_iff] at done
  obtain ⟨v,arg,l,left,r,right,merged⟩ := done
  have y := yes left
  have n := no right
  have recover (ok : Proved out.supply) : Proved r.supply := by
    unfold Proved at ok
    rw [(combine_info merged).1] at ok
    exact ok
  refine ⟨fun ok => y.prior (n.prior (recover ok)),?_,?_⟩
  · intro scope
    have sv := argument_scoped scope arg
    exact combine_ready merged scope sv (y.ready (guard_scoped scope sv))
      (n.ready (guard_scoped (p := p) scope sv))
  · intro s old ρ ok scope fits typed same real ih
    have sv := argument_scoped scope arg
    have sy := guard_scoped (p := p) (b := true) scope sv
    have sn := guard_scoped (p := p) (b := false) scope sv
    have ready := tested typed real legal arg
    have value := (argument_value real arg).2
    rw [code]
    apply Total.choose ready
    · intro hit
      apply (y.execute (n.prior (recover ok)) sy fits typed same (guarded real arg hit) ih).mono
      exact fun _ _ h => combine_result merged scope sv (y.ready sy) (n.ready sn)
        real fits (.inl ⟨value.trans hit,h⟩)
    · intro miss
      have zero := (show read s test = 0 ∨ read s test = 1 from ready.2.2).resolve_right miss
      apply (n.execute (recover ok) sn fits typed same
        (guarded (p := p) (b := false) real arg zero) ih).mono
      exact fun _ _ h => combine_result merged scope sv (y.ready sy) (n.ready sn)
        real fits (.inr ⟨value.trans zero,h⟩)

namespace BranchControls

private def proc : Proc :=
  ⟨"choose",[⟨.source "b" 0,true⟩,⟨.temp 0,false⟩],0,[],[],.skip,none⟩

private def start : Cursor :=
  { path := { vars := fun i => if i = 0 then some (.var 0) else none
              decls := [("x0_b",.bool)]
              facts := [.truth true] } }

-- Each arm allocates a version and optionally jumps out to a loop.
-- Discarding its normal path must never roll back that allocation.
private def arm (normal : Bool) (depth value : Nat) : Engine := fun _ p => do
  let u ← write p proc 1 (some (.int value))
  return if normal then ⟨some u.path,[],u.supply⟩ else ⟨none,[(depth,u.path)],u.supply⟩

private def exampleRun (l r : Bool) :=
  branch proc (.reg 0) (arm l 0 3) (arm r 1 9) [] start

private def expected (b : Bool) (name : String) (value : Nat) (out : Paths) :=
  let test := Term.eq (.var 0) (.bool b)
  ∃ q, out.normal = some q ∧ q.decls = [("x0_b",.bool),(name,.int)] ∧
    q.vars 1 = some (.var 1) ∧ q.facts = [.truth true,test,
      .imp test (.eq (.var 1) (.int value)),.imp test (word (.var 1))] ∧
    out.supply.version 1 = 2

theorem one_sided :
    (∃ out, exampleRun true false = some out ∧ out.breaks.map Prod.fst = [1] ∧
       expected true "t0_0" 3 out) ∧
    (∃ out, exampleRun false true = some out ∧ out.breaks.map Prod.fst = [0] ∧
       expected false "t0_1" 9 out) :=
  ⟨⟨_,rfl,rfl,_,rfl,rfl,rfl,rfl,rfl⟩,⟨_,rfl,rfl,_,rfl,rfl,rfl,rfl,rfl⟩⟩

theorem no_survivors : ∃ out, exampleRun false false = some out ∧
    out.normal = none ∧ out.breaks.map Prod.fst = [0,1] ∧ out.supply.version 1 = 2 :=
  ⟨_,rfl,rfl,rfl,rfl⟩

end BranchControls
end Makoto.S1.Bridge.Extended
