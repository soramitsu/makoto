import OpenLoansContext

/-! Recover the calls in a loop test and in the selected body.
A return, jump or halt in the head cannot reach its body. -/
namespace Makoto.S1.Mutable.OpenLoans
open Bridge Emit Owned
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Extended (FitsStack Target Paths roundAt)
variable {ds : Table} {id site : Nat} {f : Fn} {old s t u : State} {a b : Cmd}
    {entry : Scope} {p : Cursor} {r : Paths} {ρ : Env}
    {k : Extended.Stack} {q : Arg} {fr : Target}
    {qs rank : List Formula}

def Anchored (f : Fn) (old : State) (qs : List Formula) (a b : Cmd) (s t : State) :=
  Emit.Frame f.base (touched a b) s t ∧ Frame f old t ∧ clauses t none qs

structure Iteration (ds : Table) (id : Nat) (f : Fn) (old : State) (site : Nat)
    (a : Cmd) (q : Arg) (qs : List Formula) (b : Cmd) (s : State) : Prop where
  head : Live ds id f old a s
  jump : ∀ t, Runs ds id f a s t (.cont 0) → Anchored f old qs a b s t
  body : ∀ u, Runs ds id f a s u .next → read u q = 1 →
    Live ds id f old b u ∧
      ∀ t x, Runs ds id f b u t x → back x = true → Anchored f old qs a b s t

theorem splitRound (atFn : ds[id]? = some (.proc f))
    (done : roundAt f.base site q (run ds id f entry a) (run ds id f entry b)
      fr k p = some r) (ok : Proved r.supply) :
    ∃ l, run ds id f entry a (fr :: k) p = some l ∧ Proved l.supply ∧
      ∀ z, l.normal = some z → ∃ v right w, argument z q = some v ∧
        run ds id f entry b (fr :: k)
          ((Cursor.mk z l.supply).learn [.eq v (.bool true)]) = some right ∧
        Extended.fall f.base site fr right = some w ∧ Proved w := by
  simp only [roundAt,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at done
  obtain ⟨l,left,_,_,rest⟩ := done
  cases normal : l.normal with
  | none =>
    simp only [normal,Option.some.injEq] at rest
    subst r
    exact ⟨l,left,ok,fun z e => by rw [normal] at e; contradiction⟩
  | some h =>
    simp only [normal,Option.bind_eq_some_iff,Option.some.injEq] at rest
    obtain ⟨v,arg,other,right,w,falling,joined,merge,rfl⟩ := rest
    have valid : Proved w := by
      change Proved joined.supply at ok
      unfold Proved at ok
      rwa [Extended.exit_raised merge] at ok
    exact ⟨l,left,(run_sound atFn b right).prior (Extended.fall_prior falling valid),
      fun z e => by cases Option.some.inj (normal.symm.trans e); exact ⟨v,other,w,arg,right,falling,valid⟩⟩

theorem again {x : Flow Int} (backedge : back x = true) :
    x = .next ∨ x = .cont 0 := by
  cases x with
  | next => exact .inl rfl
  | cont d => cases d <;> first | contradiction | exact .inr rfl
  | _ => contradiction

theorem iteration (atFn : ds[id]? = some (.proc f)) (prior : Earlier ds id old)
    (done : roundAt f.base site q (run ds id f entry a) (run ds id f entry b)
      fr k p = some r) (ok : Proved r.supply)
    (stack : FitsStack (fr :: k) p.path) (ctx : Context f old entry p s ρ) :
    Iteration ds id f old site a q fr.qs b s := by
  obtain ⟨l,left,valid,right⟩ := splitRound atFn done ok
  refine ⟨⟨_,_,_,_,_,left,valid,stack,ctx⟩,?_,?_⟩
  · intro t ran
    obtain ⟨foot,frame,target,eq,restored,_⟩ := observed atFn prior left valid stack ctx ran (by simp)
    cases Option.some.inj eq
    exact ⟨left_frame foot b,frame,restored⟩
  intro u head one
  obtain ⟨foot,frame,z,σ,normal,seen,same⟩ := observed atFn prior left valid stack ctx head (by simp)
  obtain ⟨v,other,w,arg,body,falling,proved⟩ := right z normal
  have ready := (run_sound atFn a left).ready ctx.scope
  obtain ⟨before,scope⟩ := ready.1 _ normal
  have current : Context f old entry ⟨z,l.supply⟩ u σ :=
    ctx.advance frame scope seen before.length_le same
  have active := guard_context (flag := true) current arg one
  have fit : FitsStack (fr :: k) z := fun x m y h => (stack x m y h).mono before.length_le
  have safe := Extended.fall_prior falling proved
  refine ⟨⟨_,_,_,_,_,body,safe,fit,active⟩,?_⟩
  intro t x ran keep
  have full : x ≠ .cut := by rintro rfl; contradiction
  obtain ⟨changed,typed,edge⟩ := observed atFn prior body safe fit active ran full
  refine ⟨(left_frame foot b).trans (right_frame a changed),typed,?_⟩
  rcases again keep with rfl|rfl
  · obtain ⟨h,τ,atZ,live,_⟩ := edge
    obtain ⟨_,eq,restored,_⟩ := Extended.fall_descent (k := k) falling proved atZ typed.typed live
    cases Option.some.inj eq
    exact restored
  · obtain ⟨_,eq,restored,_⟩ := edge
    cases Option.some.inj eq
    exact restored

theorem Iteration.advance {g : Prop} {x : Flow Int}
    (it : Iteration ds id f old site a q qs b s)
    (ran : Run (program ds) (round id f site a q b) s t x g) (keep : back x = true) :
    Anchored f old qs a b s t := by
  cases ran with
  | cut => contradiction
  | stop first ended =>
    rcases again keep with rfl|rfl
    · contradiction
    · exact it.jump _ ⟨_,first⟩
  | seq first tail =>
    cases tail with
    | cut => contradiction
    | no _ reject => cases reject <;> contradiction
    | yes _ arm =>
      cases arm with
      | cut => contradiction
      | no _ miss => cases miss <;> contradiction
      | yes one body =>
        exact (it.body _ ⟨_,first⟩ (of_decide_eq_true one)).2 _ _ ⟨_,body⟩ keep

#print axioms splitRound
#print axioms again
#print axioms iteration
#print axioms Iteration.advance
end Makoto.S1.Mutable.OpenLoans
