import HostConditionFunction
import HostDepthStep

/-! Relate stores at two call depth limits. The input streams can
    differ when the program has no console byte reader. -/
namespace Makoto.S1.HostLive.Machine.VC.Depth
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 5000

variable {s t : Calls.State} {d e : Calls.Change} {p : Schema.Program} {f g : Func}
  {c : Raw.Config Raw.Window} {i : Nat} {k : StmtKind}
  {b b' : Raw.Budget} {obs : Obs} {w : Effects.World} {n : Nat}

def aligned (s t : Calls.State) := s.live = t.live ∧ s.saved = t.saved
def agrees (d e : Calls.Change) := aligned d.data e.data ∧ d.advice = e.advice ∧ d.result = e.result

def next (d : Calls.Change) (r : X Calls.Change) :=
  (∃ e, r = .ok e ∧ agrees d e) ∨ r = .error .limit

def quiet (p : Schema.Program) : Bool :=
  p.fns.all fun g => !Calls.byteDecl g && (Calls.opOf g).isNone

theorem called {dst : Option Nat} {args : List Schema.Arg} {ghosts : List Schema.Spec}
    (eq : aligned s t) (ok : Calls.call p s dst i args ghosts = .ok d) :
    next d (Calls.call p t dst i args ghosts) := by
  simp only [Calls.call,bindOk,mustOk,reqOk,pureOk,Prod.exists,decide_eq_true_eq,
    Bool.and_eq_true] at ok
  obtain ⟨g,found,_,sig,vs,looks,back,store,lent,_,steady,_,_,rfl⟩ := ok
  rw [eq.1] at lent
  by_cases pos : 0 < t.room
  · left
    simp only [Calls.call,bindOk,mustOk,reqOk,pureOk,Prod.exists,decide_eq_true_eq,Bool.and_eq_true]
    refine ⟨_,⟨g,found,(),sig,vs,looks,back,store,lent,(),steady,(),pos,rfl⟩,?_⟩
    simp [agrees,aligned,eq.1,eq.2]
  · right
    simp only [Calls.call,found,must,bind,Except.bind,sig.1,sig.2,Bool.and_self,
      require,ite_true,lent,steady,decide_eq_false pos,Bool.false_eq_true,ite_false]

theorem answered {u : Store} {v : Raw.Full.Value} (eq : aligned s t)
    (ok : Calls.answer p s u v = .ok d) : next d (Calls.answer p t u v) := by
  left
  unfold Calls.answer at ok ⊢
  rw [← eq.1,← eq.2]
  cases saved : s.saved with
  | nil =>
    rw [saved] at ok
    cases ok
    exact ⟨_,rfl,⟨rfl,rfl⟩,rfl,rfl⟩
  | cons up tail =>
    rw [saved] at ok
    simp only [bindOk,mustOk,reqOk,pureOk,Prod.exists] at ok ⊢
    obtain ⟨g,found,outs,r,read,_,fit,w,put,rfl⟩ := ok
    exact ⟨_,⟨g,found,outs,r,read,(),fit,w,put,rfl⟩,⟨rfl,rfl⟩,rfl,rfl⟩

theorem reached {dst : Option Nat} {args : List Schema.Arg} {ghosts : List Schema.Spec}
    (no : quiet p = true) (eq : aligned s t)
    (ok : Calls.reach p s dst i args ghosts = .ok d) :
    next d (Calls.reach p t dst i args ghosts) := by
  simp only [Calls.reach,bindOk,mustOk] at ok
  obtain ⟨g,index,hit⟩ := ok
  have ready := List.all_eq_true.mp no g (List.mem_of_getElem? index)
  simp only [Bool.and_eq_true,Bool.not_eq_true',Option.isNone_iff_eq_none] at ready
  have shut : Calls.readTarget g dst args ghosts = false := by simp [Calls.readTarget,ready.1]
  simp only [Calls.reach,index,must,bind,Except.bind,ready.2,shut,Bool.false_eq_true,ite_false] at hit ⊢
  cases out : Calls.output g dst args ghosts with
  | none => rw [out] at hit; exact called eq hit
  | some v =>
    rw [out] at hit
    dsimp only at hit ⊢
    unfold Calls.emit at hit ⊢
    rw [← eq.1]
    split at hit
    · rename_i yes
      cases hit
      exact .inl ⟨{data := t},by rw [if_pos yes],eq,rfl,rfl⟩
    · contradiction

theorem performed (no : quiet p = true) (eq : aligned s t)
    (ok : Calls.perform p s k = .ok d) : next d (Calls.perform p t k) := by
  simp only [Calls.perform,bindOk,mustOk,reqOk] at ok
  obtain ⟨g,idx,_,free,hit⟩ := ok
  rw [eq.1] at idx free
  simp only [Calls.perform,idx,must,bind,Except.bind,free,require,ite_true]
  split at hit
  · exact reached no eq hit
  · rename_i arg
    cases arg with
    | none =>
      exact answered eq (by simpa [bindOk,pureOk,eq.1] using hit)
    | some x =>
      simp only [bindOk,mustOk] at hit
      obtain ⟨⟨v,u⟩,read,ok⟩ := hit
      rw [eq.1] at read
      simp only [read]
      exact answered eq ok
  · simp only [bindOk,pureOk] at hit
    obtain ⟨e,ran,rfl⟩ := hit
    rw [eq.1] at ran
    simp only [ran]
    refine .inl ⟨_,rfl,?_⟩
    simp [agrees,aligned,eq.1,eq.2]

theorem effect (no : quiet p = true) (eq : aligned s t) {stack : Raw.Spine Raw.Window}
    (ok : effectAt Raw.machine Calls.engine p f s stack = .ok d) :
    next d (effectAt Raw.machine Calls.engine p f t stack) := by
  match stack with
  | [] => contradiction
  | .block x :: _ =>
    rw [effectAt] at ok ⊢
    cases read : Raw.machine.fetch x with
    | none => rw [read] at ok; cases ok; exact .inl ⟨_,rfl,eq,rfl,rfl⟩
    | some pair =>
      obtain ⟨stmt,rest⟩ := pair
      rw [read] at ok
      exact performed no eq ok
  | .loop l phase flag :: tail =>
    cases phase <;> simp only [effectAt] at ok ⊢
    all_goals try cases ok; exact .inl ⟨_,rfl,eq,rfl,rfl⟩
    simp only [Calls.engine,Calls.branch,bindOk,reqOk,pureOk] at ok
    obtain ⟨_,free,e,ran,rfl⟩ := ok
    rw [eq.1] at free ran
    left
    simp only [Calls.engine,Calls.branch,bindOk,reqOk,pureOk]
    refine ⟨_,⟨(),free,e,ran,rfl⟩,?_⟩
    simp [agrees,aligned,eq.1,eq.2]

#print axioms effect
#print axioms reached
end Makoto.S1.HostLive.Machine.VC.Depth
