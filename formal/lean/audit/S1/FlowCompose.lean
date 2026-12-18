import FlowModel

namespace Makoto.S1.Bridge.Total
open Emit

variable {ds : Table} {id site : Nat} {f : Proc} {a b : Stmt} {test : Arg}

def Verified (ds : Table) (id : Nat) (f : Proc) :=
  ∀ s, pre f s → Triple ds (code ds id f f.body) s (returns (function ds id f) s)

def Earlier (ds : Table) (id : Nat) :=
  ∀ j g, priority ds j < priority ds id → ds[j]? = some (.proc g) → Verified ds j g

theorem models_call {dst j : Nat} {args : List Arg}
    (legal : Static ds id f (.call site dst j args)) (prior : Earlier ds id) :
    Models ds id f (.call site dst j args) := by
  intro p exit u s old ρ done ok scope typed same real
  obtain ⟨dest,lt,⟨g,callee⟩,words⟩ := legal
  obtain ⟨out,invoked,rfl,raised⟩ := call_goals done ok
  obtain ⟨ready,len,adm,_,after⟩ := invoke_typed callee invoked raised real scope typed words
  apply call callee ready len adm (prior j g lt callee _ adm)
  intro v result
  obtain ⟨updated,σ,ext,reached⟩ := after v result
  exact ⟨updated,same.set dest,out.path,σ,rfl,reached,ext⟩

theorem models_seq (left : Models ds id f a) (right : Models ds id f b) :
    Models ds id f (.seq a b) := by
  intro p exit u s old ρ done ok scope typed same real
  obtain ⟨m,w,first,rest⟩ := seq_parts done
  have sub := left first (run_prior rest ok) scope typed same real
  rw [code]
  apply seq sub
  · intro t out
    obtain ⟨live,frame,q,σ,eq,reached,ext⟩ := out
    cases Option.some.inj eq
    obtain ⟨larger,ready⟩ := run_scoped first scope
    apply (right rest ok ready live frame reached).mono
    intro y x r
    cases x with
    | next =>
      obtain ⟨yt,ys,z,τ,e,final,preserve⟩ := r
      exact ⟨yt,ys,z,τ,e,final,fun i h => (ext i h).trans
        (preserve i (Nat.lt_of_lt_of_le h larger.length_le))⟩
    | _ => exact r
  · intro t x notNext r
    cases x <;> simp [Output] at r notNext

private theorem branch_result {p : Cursor} {s old t : State} {ρ : Env} {out : Option Path}
    {v : Term} {l r : Option Path} {w z : Supply} {x : Flow Int}
    (scope : Scoped p.path) (real : Realizes p.path s ρ) (sv : Within p.path.decls.length v)
    (left : run ds f a (p.learn [.eq v (.bool true)]) = some (l,w))
    (right : run ds f b ⟨(p.learn [.eq v (.bool false)]).path,w⟩ = some (r,z))
    (combine : (l = none ∧ r = none ∧ out = none) ∨
       ∃ l' r' q, l = some l' ∧ r = some r' ∧ out = some q.path ∧
         merge f p.path (.eq v (.bool true)) (.eq v (.bool false)) ⟨l',w⟩ ⟨r',z⟩ = some q)
    (either : (v.val ρ = 1 ∧ Output f old (p.learn [.eq v (.bool true)]).path ρ l t x) ∨
      (v.val ρ = 0 ∧ Output f old (p.learn [.eq v (.bool false)]).path ρ r t x)) :
    Output f old p.path ρ out t x := by
  rcases combine with ⟨rfl,rfl,rfl⟩ | ⟨l',r',q,rfl,rfl,rfl,merged⟩
  · cases x <;> simp [Output] at either ⊢ <;> grind
  cases x with
  | next =>
    obtain ⟨pl,sl⟩ := run_scoped left (guard_scoped scope sv)
    obtain ⟨pr,sr⟩ := run_scoped right (guard_scoped (p := ⟨p.path,w⟩) scope sv)
    have join (σ : Env) (same : ∀ i, i < p.path.decls.length → ρ i = σ i)
        (typed : Typed f t) (saved : Same f old t)
        (edge : (v.val σ = 1 ∧ Realizes l' t σ) ∨ (v.val σ = 0 ∧ Realizes r' t σ)) :
        Output f old p.path ρ (some q.path) t .next := by
      have taken : ((Term.eq v (.bool true)).holds σ ∧ ¬(Term.eq v (.bool false)).holds σ ∧
          Realizes l' t σ) ∨ ((Term.eq v (.bool false)).holds σ ∧
            ¬(Term.eq v (.bool true)).holds σ ∧ Realizes r' t σ) := by
        rcases edge with ⟨eq,h⟩ | ⟨eq,h⟩ <;> simp [Term.holds,Term.val,eq,h]
      obtain ⟨_,τ,final,keep⟩ := merge_sound merged scope sl sr ⟨sv,trivial⟩ ⟨sv,trivial⟩
        pl pr (real.stable scope same).2.1 typed taken
      exact ⟨typed,saved,q.path,τ,rfl,final,fun i hi => (same i hi).trans (keep i hi).symm⟩
    rcases either with ⟨eq,typed,saved,_,σ,m,reached,ext⟩ | ⟨eq,typed,saved,_,σ,m,reached,ext⟩
    · cases Option.some.inj m
      exact join σ ext typed saved (.inl ⟨(sv.stable ext).symm.trans eq,reached⟩)
    · cases Option.some.inj m
      exact join σ ext typed saved (.inr ⟨(sv.stable ext).symm.trans eq,reached⟩)
  | _ => simp [Output] at either

theorem models_branch (legal : Test f test)
    (yes : Models ds id f a) (no : Models ds id f b) :
    Models ds id f (.branch site test a b) := by
  intro p exit u s old ρ done ok scope typed same real
  obtain ⟨v,l,w,r,z,arg,left,right,eq,merge⟩ := branch_parts done
  have value := (argument_value real arg).2
  have sv := argument_scoped scope arg
  have ready := tested typed real legal arg
  unfold Proved at ok
  rw [eq] at ok
  rw [code]
  apply choose ready
  · intro hit
    apply (yes left (run_prior right ok) (guard_scoped scope sv) typed same
      (guarded real arg hit)).mono
    exact fun _ _ h => branch_result scope real sv left right merge (.inl ⟨value.trans hit,h⟩)
  · intro miss
    have zero := (show read s test = 0 ∨ read s test = 1 from ready.2.2).resolve_right miss
    apply (no right ok (guard_scoped (p := ⟨p.path,w⟩) scope sv) typed same
      (guarded (p := p) (b := false) real arg zero)).mono
    exact fun _ _ h => branch_result scope real sv left right merge (.inr ⟨value.trans zero,h⟩)

end Makoto.S1.Bridge.Total
