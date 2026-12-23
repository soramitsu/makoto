import FrameLoopDecode
import FrameLoopRun
import ForestReplay

/-! Execute the collected allocator and helper calls, including the
helper body from the decoded function table. -/
namespace Makoto.S1.FrameLoop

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

def site (p : Schema.Program) (q : Shape) (oracle : Heap.Oracle) : Forest.Action :=
  match Forest.callSites p with
  | [alloc,helper] => Forest.runSite p alloc helper q.call oracle 3
  | _ => fun _ _ => none

def replay (p : Schema.Program) (q : Shape) (oracle : Heap.Oracle) :=
  Grid.start 0 5 6 (site p q oracle)

theorem replay_eq (h : interpret p = some q) (link : Connected p q) :
    replay p q = run q := by
  unfold Connected plans at link
  obtain ⟨alloc,rest,sites,first,tail⟩ := List.map_eq_cons_iff.mp link
  obtain ⟨helper,last,second⟩ := List.map_eq_singleton_iff.mp tail
  obtain ⟨index,ba⟩ := Prod.mk.inj first
  obtain ⟨_,bh⟩ := Prod.mk.inj second
  have actual := Forest.ordinary_binding bh (by change (5 : Nat) ≠ 8; decide)
  let invoke := fun (plan : Mixed.Plan) (t : Frame) => do
    let (saved,input) ← Mixed.prepare t plan
    let out ← Chain.runAt p plan.id input
    Mixed.finish plan saved out .unit
  have same : Chain.invoke (q.call.plan 9) = invoke (q.call.plan 9) := by
    funext t
    simp only [invoke,Chain.invoke,Forest.Call.plan,funext (run_put h)]
  have step : site p q = fun oracle => q.call.step oracle 3 3 9 5 := by
    funext oracle s c
    simp only [site,sites,last,Forest.runSite,Forest.Call.step,ba,actual,same,index,Forest.allocPlan]
    rfl
  funext oracle
  rw [replay,run,step]

end Makoto.S1.FrameLoop
