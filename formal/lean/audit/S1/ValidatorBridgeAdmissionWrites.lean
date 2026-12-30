import ValidatorBridgeAdmission

/-! Freshness across a statement sequence, path joins and loop back
    edges. The state records possible initialization. Models converts a
    negative entry to absence of owners, not absence of a scalar value. -/
namespace Makoto.S1.ValidatorBridge.Flow.Joins.Admission
open Schema Raw Raw.Full Static
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {fuel i j : Nat} {code : Block} {sp : Span}
    {s a b : St} {rv : Rvalue} {out : Out} {xs : List St}

theorem installed {check : Check} (ok : visit p f check (.Let i rv) s = some out) :
    s.may i = false ∧ ∃ u, out.next = some u ∧ u.may i = true := by
  have prior := free ok
  simp only [visit,fresh,prior,Bool.not_false,if_true,inspect,inspectWith,Static.action,
    Option.map_eq_some_iff] at ok
  obtain ⟨u,ok,rfl⟩ := ok
  refine ⟨prior,u,rfl,?_⟩
  simp only [Static.atomic,Static.bind,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,_,_,_,_,_,set⟩ := ok
  cases h : u.may i with
  | true => rfl
  | false =>
    have impossible := maySet (setUnfold set).2.2.1 h
    simp at impossible

theorem startsWithLet (ok : walk p f fuel (⟨.Let i rv,j,sp⟩::code) s = some out) :
    s.may i = false ∧
      ∃ n u result, fuel = n+1 ∧ u.may i = true ∧ walk p f n code u = some result := by
  cases fuel with
  | zero => cases ok
  | succ n =>
    simp only [walk,scanWith,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨step,first,more⟩ := ok
    obtain ⟨prior,u,next,full⟩ := installed first
    simp only [next,Option.bind_eq_some_iff] at more
    obtain ⟨result,tail,_⟩ := more
    exact ⟨prior,n,u,result,rfl,full,tail⟩

theorem repeated {other : Rvalue} {k : Nat} {at' : Span} :
    walk p f fuel (⟨.Let i rv,j,sp⟩::⟨.Let i other,k,at'⟩::code) s = none := by
  cases h : walk p f fuel (⟨.Let i rv,j,sp⟩::⟨.Let i other,k,at'⟩::code) s with
  | none => rfl
  | some =>
    obtain ⟨_,_,_,_,_,full,tail⟩ := startsWithLet h
    exact Bool.noConfusion (full.symm.trans (startsWithLet tail).1)

theorem incoming (fresh : (xs.foldl Static.merge s).may i = false) :
    s.may i = false ∧ ∀ st ∈ xs, st.may i = false := by
  induction xs generalizing s with
  | nil => exact ⟨fresh,by simp⟩
  | cons x xs ih =>
    obtain ⟨join,rest⟩ := ih (s := Static.merge s x) fresh
    obtain ⟨left,right⟩ := zipMay (xs := s.maybe) (ys := x.maybe) (l := i) join
    refine ⟨left,?_⟩
    intro u mem
    rcases List.mem_cons.mp mem with same|tail
    · exact same.symm ▸ right
    exact rest u tail

theorem joined (ok : walk p f fuel (⟨.Let i rv,j,sp⟩::code) s = some out)
    (merge : gather xs = some (some s)) : ∀ u ∈ xs, u.may i = false := by
  have meet := gathered merge
  cases xs with
  | nil => contradiction
  | cons u us =>
    cases Option.some.inj meet
    have fact := incoming (s := u) (xs := us) (i := i) (startsWithLet ok).1
    simpa only [List.forall_mem_cons] using fact

theorem owners {store : Store} {v : Value} (model : Models p f a store)
    (slot : store.locals[i]? = some v) (merge : gather xs = some (some s)) (edge : a ∈ xs)
    (ok : walk p f fuel (⟨.Let i rv,j,sp⟩::code) s = some out) :
    v.owners = [] := model.none i v (joined ok merge a edge) slot

theorem stationary {pass : St → Option Static.Round} {r : Static.Round}
    (ok : iterate pass fuel s = some r) :
    ∃ t, pass t = some r ∧ r.back.foldl Static.merge t = t := by
  induction fuel generalizing s with
  | zero => cases ok
  | succ n ih =>
    simp only [iterate,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨round,run,u,back,tail⟩ := ok
    split at tail
    · rename_i equal
      cases tail
      exact ⟨s,run,(folded back).trans equal⟩
    exact ih tail

theorem backEdges {cond : Operand} {body : St → Option Out} {r : Static.Round} {n : Nat}
    (ok : iterate (Static.round p f (walk p f n (⟨.Let i rv,j,sp⟩::code)) cond body)
      fuel s = some r) : ∀ u ∈ r.back, u.may i = false := by
  obtain ⟨t,pass,stable⟩ := stationary ok
  simp only [Static.round,Option.bind_eq_bind,Option.bind_eq_some_iff] at pass
  obtain ⟨_,head,_⟩ := pass
  exact (incoming (xs := r.back) (s := t) (i := i) (by rw [stable]; exact (startsWithLet head).1)).2

#print axioms stationary
#print axioms backEdges
#print axioms installed
#print axioms startsWithLet
#print axioms repeated
#print axioms incoming
#print axioms joined
#print axioms owners
end Makoto.S1.ValidatorBridge.Flow.Joins.Admission
