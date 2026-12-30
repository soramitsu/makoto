import HostFlowDynamic

/-! The one-extra-frame bound is sharp on direct recursion. This is
    a control result under successful argument evaluation. It does
    not certify the preconditions or termination of a self-call. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic
open Schema Raw
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

variable {p : Schema.Program} {f : Func} {i n : Nat} {b : Raw.Budget} {code : Block}

/-- The entry re-enters itself before executing any other statement. -/
def Direct (i : Nat) (code : Block) : Prop :=
  ∃ dst args ghosts site span tail,
    code = ⟨.Call dst (.Fn i) args ghosts,site,span⟩ :: tail

theorem noScan (index : p.fns[i]? = some f) (body : f.body = some code)
    (direct : Direct i code) (fuel depth : Nat) :
    Ceiling.scan p fuel depth code = false := by
  obtain ⟨dst,args,ghosts,site,span,tail,rfl⟩ := direct
  induction fuel generalizing depth with
  | zero => rfl
  | succ fuel ih =>
    rw [Ceiling.scan]
    simp only [List.all_cons,index,Option.bind_some,body,ih,Bool.and_false,Bool.false_and]

def descend (p : Schema.Program) (b : Raw.Budget) (i : Nat) (code : Block) :
    Nat → Option (Raw.Config Window)
  | 0 => some ⟨Raw.start machine i code,[],0⟩
  | k+1 => do
    let z ← descend p b i code k
    let next := Raw.step machine p b {} z
    guard (next.status = .running)
    return next.state

theorem enterAgain (index : p.fns[i]? = some f) (body : f.body = some code)
    (direct : Direct i code) {c : Raw.Config Window}
    (top : c.live = Raw.start machine i code) (enough : c.ticks < b.steps) :
    let e := Raw.step machine p b {} c
    e.state.ticks = c.ticks + 1 ∧
    (c.saved.length + 1 < b.depth →
      e.status = .running ∧ e.state.saved.length = c.saved.length+1 ∧ e.state.live = c.live) ∧
    (b.depth ≤ c.saved.length + 1 → e.status = .abort .depth) := by
  obtain ⟨dst,args,ghosts,site,span,tail,rfl⟩ := direct
  simp only [Raw.step,top,Raw.start,machine,Raw.dispatch,Raw.advance,List.getElem?_cons_zero,
    Option.map_some,Raw.fetch,Raw.locking,Raw.plan,Raw.invoke,index,body,Raw.act]
  simp [Nat.not_lt.mpr enough]
  split <;> simp_all <;> omega

theorem fullStack (index : p.fns[i]? = some f) (body : f.body = some code)
    (direct : Direct i code) (room : n < b.depth) (time : n ≤ b.steps) :
    ∃ c, descend p b i code n = some c ∧ c.ticks = n ∧ c.saved.length = n ∧
      c.live = Raw.start machine i code := by
  induction n with
  | zero => exact ⟨_,rfl,rfl,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨c,found,ticks,length,top⟩ := ih (by omega) (by omega)
    obtain ⟨next,go,_⟩ := enterAgain (b := b) index body direct top (by omega)
    obtain ⟨ran,size,frame⟩ := go (by omega)
    refine ⟨_,?_,next.trans (by rw [ticks]),size.trans (by rw [length]),frame.trans top⟩
    rw [descend,found]
    simp [ran,guard]

/-- At positive equal budgets the next charged call fails on depth,
    although the statement clock still had room for it. -/
theorem tight (index : p.fns[i]? = some f) (body : f.body = some code)
    (direct : Direct i code) (n : Nat) :
    let b : Raw.Budget := ⟨n+1,n+1⟩
    ∃ c, descend p b i code n = some c ∧ c.ticks = n ∧ c.saved.length = n ∧
      (Raw.step machine p b {} c).status = .abort .depth := by
  let b : Raw.Budget := ⟨n+1,n+1⟩
  obtain ⟨c,found,ticks,length,top⟩ := fullStack (n := n) (b := b) index body direct
    (Nat.lt_succ_self _) (Nat.le_succ _)
  exact ⟨c,found,ticks,length,(enterAgain (b := b) index body direct top
    (by simp [b,ticks])).2.2 (by simp [b,length])⟩

#print axioms noScan
#print axioms enterAgain
#print axioms fullStack
#print axioms tight
end Makoto.S1.HostLive.StaticFlow.Dynamic
