import WeightedDecode
import WeightedRunCode
import ChainHelper

/-! Replay the allocator and helper bindings from the actual four Core
calls. Allocation reads the original parameter, while range checks read
the copied counter and the weighted total at the last level. -/
namespace Makoto.S1.Weighted
open Forest (Action callSites binding allocPlan)

variable {p : Schema.Program} {q : Shape}

theorem run_put (h : interpret p = some q) (s : Frame) : Chain.runAt p 5 s = Chain.put s := by
  have ok := put_body h
  unfold Chain.putBody at ok
  split at ok
  · rename_i body
    unfold Chain.runAt
    rw [body]
    simp [Chain.runBody]
    rfl
  · contradiction

private def invoke (p : Schema.Program) (plan : Mixed.Plan) (s : Frame) : Option Frame := do
  let (saved,input) ← Mixed.prepare s plan
  let out ← Chain.runAt p plan.id input
  Mixed.finish plan saved out .unit

def runSite (p : Schema.Program) (alloc helper : Schema.Stmt) (g : Grid.Call)
    (oracle : Heap.Oracle) (r d : Nat) : Action := fun s cursor => do
  let plan ← binding p alloc
  let dst ← plan.dst
  let ((grant,t),next) ← Chain.runBox plan dst s oracle cursor
  if grant then
    let checked ← ranges g alloc.site r d dst t
    let call ← Mixed.atCall p helper
    return (← invoke p call checked,next)
  return (t,next)

theorem run_site_of {r dst : Nat} {g : Grid.Call} {alloc helper : Schema.Stmt}
    (h : interpret p = some q) (ba : binding p alloc = some (allocPlan r dst))
    (bh : binding p helper = some (g.plan dst)) (oracle : Heap.Oracle) (d : Nat) :
    runSite p alloc helper g oracle r d = step g oracle r d dst alloc.site := by
  have call := Forest.ordinary_binding bh (by change (5 : Nat) ≠ 8; decide)
  have same : invoke p (g.plan dst) = Chain.invoke (g.plan dst) := by
    funext t
    simp only [invoke,Chain.invoke,Grid.Call.plan,funext (run_put h)]
  funext s cursor
  simp [runSite,step,ba,call,same,allocPlan]

def Shape.replay (q : Shape) (p : Schema.Program) (oracle : Heap.Oracle) (fuel : Nat) : Action :=
  let r := q.sizes.length
  let d := q.layers.length
  match callSites p with
  | [a,b,c,e] => q.nested (runSite p a b q.yes oracle r d) (runSite p c e q.no oracle r d) fuel
  | _ => fun _ _ => none

theorem replay_fn (h : interpret p = some q) (link : Connected p q) :
    q.replay p = q.run := by
  have plans := link.1
  unfold Shape.plans at plans
  obtain ⟨a,_,ha,first,tail⟩ := List.map_eq_cons_iff.mp plans
  obtain ⟨b,_,hb,second,tail⟩ := List.map_eq_cons_iff.mp tail
  obtain ⟨c,_,hc,third,tail⟩ := List.map_eq_cons_iff.mp tail
  obtain ⟨d,hd,fourth⟩ := List.map_eq_singleton_iff.mp tail
  obtain ⟨sa,ba⟩ := Prod.mk.inj first
  obtain ⟨_,bb⟩ := Prod.mk.inj second
  obtain ⟨sc,bc⟩ := Prod.mk.inj third
  obtain ⟨_,bd⟩ := Prod.mk.inj fourth
  funext oracle fuel
  simp only [Shape.replay,Shape.run,ha,hb,hc,hd,run_site_of h ba bb,run_site_of h bc bd,sa,sc]

end Makoto.S1.Weighted
