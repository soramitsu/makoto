import DataBoxOracle

/-! The call rule is local to a single activation. It uses the static
    operand rules for the payload and the normal call destination rule. -/
namespace Makoto.S1.Raw.Full.BoxOracle
open Schema Static
set_option autoImplicit false
set_option maxHeartbeats 2000000

def check (p : Program) (f : Func) (st : St) (l i : Nat) (o : Operand) : Option St := do
  let ty ← inputType p f i
  let (t,u) ← operand p f st o
  guard (t = ty)
  Calls.deliver p f u (some l) (.Option (.Box ty)) [.Value o]

variable {oracle : Oracle} {s u : State} {p : Program} {f : Func} {i l a : Nat} {o : Operand}
variable {st z : St} {as : List Nat}

theorem bodyless {ty : Ty} (ok : inputType p f i = some ty) :
    ∃ g, p.fns[i]? = some g ∧ g.body = none := by
  simp only [inputType,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨g,found,ok⟩ := ok
  refine ⟨g,found,?_⟩
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  simp only [Option.bind_eq_some_iff,Static.guarded] at ok
  exact Calls.opBody ok.choose_spec.1.1

/-- The selected local holds the concrete result. A refused allocation
    retires all the owners of the actual moved argument. -/
def Response (oracle : Oracle) (s : State) (l : Nat) (o : Operand) (u : State) : Prop :=
  u.next = s.next+1 ∧ ∃ x t, readOperand s.store o = some (x,t) ∧
    if oracle s.next then ∃ a as, s.stock = a::as ∧ u.stock = as ∧
      u.store.locals[l]? = some (.node .some [.node (.box a) [x]]) ∧ u.store.retired = s.store.retired
    else u.stock = s.stock ∧ u.store.locals[l]? = some (.node .none []) ∧
      u.store.retired = x.owners ++ s.store.retired

theorem enough (ok : Response oracle s l o u) : s.stock.length ≤ u.stock.length+1 := by
  obtain ⟨_,_,_,_,h⟩ := ok
  split at h
  · obtain ⟨_,_,before,after,_⟩ := h; simp [before,after]
  · simp [h.1]

/-- An admissible argument always produces a typed result under either
    oracle choice. No precondition mentions the oracle's answer. -/
theorem checked (models : Models p f st s.store) (stock : s.stock = a::as)
    (ok : check p f st l i o = some z) (oracle : Oracle) :
    ∃ u, perform oracle p f s (.Call (some l) (.Fn i) [.Value o] []) = .ok {data := u} ∧
      Models p f z u.store ∧ Response oracle s l o u := by
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Prod.exists] at ok
  obtain ⟨ty,declaration,_,mid,argument,_,rfl,binding⟩ := ok
  obtain ⟨x,t,read,typed,models⟩ := operandOk models argument
  obtain ⟨_,_,bound⟩ := Calls.delivered binding
  have unchanged := (operandCount 0 read).2
  have step := (drawn x oracle s.next t a as).2.2
  rw [← stock] at step
  cases choice : oracle s.next
  · rw [choice] at step
    have m : Models p f mid {t with retired := x.owners ++ t.retired} := retire models
    obtain ⟨w,slot,sent,_,model⟩ := entered' m bound .none
    refine ⟨⟨w,s.next+1,s.stock⟩,?_,model,rfl,x,t,read,?_⟩
    · simp [perform,select,declaration,require,install,read,step,delivered.mpr sent,must]; rfl
    · simp [choice,slotEq slot,(assignCount 0 sent).2,unchanged]
  · rw [choice] at step
    obtain ⟨w,slot,sent,_,model⟩ := entered' models bound (.some (.box typed (i := a)))
    refine ⟨⟨w,s.next+1,as⟩,?_,model,rfl,x,t,read,?_⟩
    · simp [perform,select,declaration,require,install,read,step,delivered.mpr sent,must]; rfl
    · rw [choice,if_pos rfl]
      exact ⟨a,as,stock,rfl,slotEq slot,(assignCount 0 sent).2.trans unchanged⟩

/-- With enough budget for this statement the raw cursor takes a single
    ordinary step. The stack, the return value and the oracle of the rest
    of the computation are not chosen by the proof. -/
theorem progresses {b : Budget} {c : Config Window} {w next : Window} {k : Spine Window}
    {site : Nat} {span : Span} (closed : Closed p f) (models : Models p f st s.store)
    (stock : s.stock = a::as) (ok : check p f st l i o = some z)
    (top : c.live.stack = .block w::k)
    (found : machine.fetch w = some (⟨.Call (some l) (.Fn i) [.Value o] [],site,span⟩,next))
    (room : c.ticks < b.steps) (distinct : ((engine oracle).books s).Nodup) :
    ∃ u, effectAt machine (engine oracle) p f s c.live.stack = .ok {data := u} ∧
      (step machine p b {} c).status = .running ∧
      (step machine p b {} c).state = {c with live := {c.live with stack := .block next::k, waited := false}, ticks := c.ticks+1} ∧ valid (engine oracle) p f s u ∧ Models p f z u.store ∧ Response oracle s l o u := by
  obtain ⟨u,ran,post,answer⟩ := checked models stock ok oracle
  have balance := (performs ran).1
  have preserve := checkedStep (p := p) (f := f) balance distinct (shaped closed post) rfl
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨ty,decl,_⟩ := ok
  obtain ⟨g,fn,no⟩ := bodyless decl
  refine ⟨u,?_,?_,?_,preserve,post,answer⟩
  · rw [top]
    simp only [effectAt,found]
    exact ran
  all_goals
    rw [fetched' top found room rfl]
    simp [plan,invoke,fn,no,act]

#print axioms checked
#print axioms progresses
end Makoto.S1.Raw.Full.BoxOracle
