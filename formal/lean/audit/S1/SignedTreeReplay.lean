import SignedTreeOrder
import SignedTreeRun
import ChainHelper

/-! Execute the collected allocator and helper calls, including the
helper body from the decoded function table. -/
namespace Makoto.S1.SignedTree

variable {p : Schema.Program} {q : Shape}

theorem run_put (h : interpret p = some q) (s : Frame) :
    Chain.runAt p 5 s = Chain.put s := by
  have ok := helper_body h
  unfold Chain.putBody at ok
  split at ok
  · rename_i body
    unfold Chain.runAt
    rw [body]
    simp [Chain.runBody]
    rfl
  contradiction

private def invoke (p : Schema.Program) (plan : Mixed.Plan) (s : Frame) : Option Frame := do
  let (saved,input) ← Mixed.prepare s plan
  let out ← Chain.runAt p plan.id input
  Mixed.finish plan saved out .unit

def runSite (p : Schema.Program) (q : Shape) (oracle : Heap.Oracle) (s : Frame) (c : Nat) :
    Option (Frame × Nat) := do
  let [alloc,helper] := Forest.callSites p | none
  let plan ← Forest.binding p alloc
  let dst ← plan.dst
  let ((grant,v),next) ← Chain.runBox plan dst s oracle c
  if grant then
    let checked ← q.checkRanges v
    let call ← Mixed.atCall p helper
    return (← invoke p call checked,next)
  return (v,next)

def replay (p : Schema.Program) (q : Shape) (oracle : Heap.Oracle) :=
  q.executeAt (runSite p q oracle) q.loops 0

theorem replay_eq (h : interpret p = some q) (link : Connected q p) :
    replay p q = run q := by
  unfold Connected Shape.plans at link
  obtain ⟨alloc,rest,sites,first,tail⟩ := List.map_eq_cons_iff.mp link
  obtain ⟨helper,last,second⟩ := List.map_eq_singleton_iff.mp tail
  obtain ⟨_,ba⟩ := Prod.mk.inj first
  obtain ⟨_,bh⟩ := Prod.mk.inj second
  have call := Forest.ordinary_binding bh (by change (5 : Nat) ≠ 8; decide)
  have same : invoke p q.plan = Chain.invoke q.plan := by
    funext t
    simp only [invoke,Chain.invoke,Shape.plan,funext (run_put h)]
  have step : runSite p q = q.attempt := by
    funext oracle s c
    simp [runSite,Shape.attempt,sites,last,ba,call,same,Forest.allocPlan]
  funext oracle
  rw [replay,run,step]

end Makoto.S1.SignedTree
