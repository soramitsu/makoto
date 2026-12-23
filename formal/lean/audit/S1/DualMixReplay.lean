import DualMixDecode
import DualMixRun
import ChainHelper

/-! Execute the collected allocator and helper calls, including the
helper body from the decoded function table. -/
namespace Makoto.S1.DualMix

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

def replay (p : Schema.Program) (oracle : Heap.Oracle) (s : Frame) (c : Nat) :
    Option (Frame × Nat) := do
  let t ← (DualSlice.calculate 3 5 s).toOption
  let [alloc,helper] := Forest.callSites p | none
  let plan ← Forest.binding p alloc
  let dst ← plan.dst
  let ((grant,v),next) ← Chain.runBox plan dst t oracle c
  if grant then
    let checked ← ranges v
    let call ← Mixed.atCall p helper
    return (← invoke p call checked,next)
  return (v,next)

theorem replay_eq (h : interpret p = some q) (link : Connected p) :
    replay p = run := by
  unfold Connected plans at link
  obtain ⟨alloc,rest,sites,first,tail⟩ := List.map_eq_cons_iff.mp link
  obtain ⟨helper,last,second⟩ := List.map_eq_singleton_iff.mp tail
  obtain ⟨_,ba⟩ := Prod.mk.inj first
  obtain ⟨_,bh⟩ := Prod.mk.inj second
  have call := Forest.ordinary_binding bh (by change (5 : Nat) ≠ 8; decide)
  have same : invoke p ((windows 0 0).plan 16) = Chain.invoke ((windows 0 0).plan 16) := by
    funext t
    simp only [invoke,Chain.invoke,Forest.Call.plan,funext (run_put h)]
  funext oracle s c
  simp [replay,run,attempt,sites,last,ba,call,same,Forest.allocPlan]

end Makoto.S1.DualMix
