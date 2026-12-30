import HostProjectedSyntax
import HostProjectedStack

/-! Bind the read to the active declaration and shared views. The
    dynamic checks alone recover the footprint used for conservation. -/
namespace Makoto.S1.HostReserve.Projected
open Schema Raw Full HostLive
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {st mid u : Static.St} {s h t : Store}
    {k : StmtKind} {dst i fresh : Nat} {q : Schema.Place} {o : Schema.Operand}

variable {r : Plan} {x : Input} {m : Calls.State}

def prepare (p : Schema.Program) (m : Calls.State) (k : StmtKind) :
    Option (Plan × Input) := do
  let f ← p.fns[m.live.fid]?
  let r ← readPlan p f k
  guard (HostBox.clear m r.call ∧ vacant m.live.store r.dst)
  let x ← inspect p f m.live.store r
  guard (fits p false 64 (.Vec r.elem) x.before)
  return (r,x)

theorem Rule.fitted (rule : Rule p f st k r u) (ready : Ready p s r x) :
    fits p false 64 (.Vec r.elem) x.before = true := by
  obtain ⟨g,_,sig⟩ := rule.record
  unfold signature at sig
  split at sig <;> try contradiction
  rename_i a b _ slots
  simp only [decide_eq_true_eq] at sig
  obtain ⟨_,_,_,_,_,_,_,ty,_,_,_,_,_,declared⟩ := sig
  have slot : g.locals[0]? = some a := by rw [slots]; rfl
  have bounded := (Calls.declaredParts declared).2.1.locals 0 a slot
  have h := ready.fits
  rw [← ty] at h ⊢
  exact Static.slotFits bounded h

theorem Rule.prepare (rule : Rule p f st k r u)
    (live : StaticSite.Frame p f (Calls.viewsOf f) st m)
    (names : m.live.store.every StaticVec.label = true) :
    ∃ x, Projected.prepare p m k = some (r,x) ∧ Ready p m.live.store r x := by
  obtain ⟨x,read,ready⟩ := rule.inspect live.model names
  have clear : HostBox.clear m r.call = true := by
    unfold HostBox.clear
    rw [live.shared]
    exact (Bool.and_eq_true_iff.mp rule.quiet).1
  obtain ⟨⟨decl,index,ty⟩,v,slot,_⟩ := rule.blank live.model
  have blank : vacant m.live.store r.dst = true := by
    have typed := live.model.typed _ _ _ slot index
    rw [ty] at typed
    unfold vacant
    rw [slot]
    cases typed <;> rfl
  exact ⟨x,by simp [Projected.prepare,live.active,rule.readPlan,clear,blank,read,
    rule.fitted ready,guard],ready⟩

theorem inspected (ok : inspect p f s r = some x) :
    locate s r.target = some (x.container,x.path,x.before) := by
  simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,found,ok⟩ := ok
  split at ok <;> try contradiction
  simp only [Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,_,ok⟩ := ok
  split at ok <;> try contradiction
  cases ok
  exact found

theorem prepared (ok : prepare p m k = some (r,x)) :
    k = r.call ∧ HostBox.clear m r.call = true ∧ Access m.live.store r x := by
  simp only [prepare,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨f,_,_,hit,_,⟨clear,blank⟩,_,input,_,_,rfl,rfl⟩ := ok
  obtain ⟨eq,ne⟩ := parsed hit
  refine ⟨eq,clear,inspected input,ne,?_⟩
  unfold vacant at blank
  split at blank <;> try contradiction
  all_goals exact ⟨_,by assumption,by simp [Full.Value.owners,Kind.owns]⟩

#print axioms Rule.fitted
#print axioms Rule.prepare
#print axioms inspected
#print axioms prepared
end Makoto.S1.HostReserve.Projected
