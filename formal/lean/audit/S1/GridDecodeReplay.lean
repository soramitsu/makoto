import GridDecode
import GridRunCode
import ChainHelper

/-! Execute the calls actually observed in Core. Selection and both
countdown loops are shared with the execution model. A successful
allocation alone reaches the helper body and its checked loans. -/
namespace Makoto.S1.Grid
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

def runSite (p : Schema.Program) (alloc helper : Schema.Stmt) (g : Call)
    (oracle : Heap.Oracle) (n : Nat) : Action := fun s cursor => do
  let plan ← binding p alloc
  let dst ← plan.dst
  let ((grant,t),next) ← Chain.runBox plan dst s oracle cursor
  if grant then
    let checked ← g.ranges alloc.site n dst t
    let call ← Mixed.atCall p helper
    return (← invoke p call checked,next)
  return (t,next)

theorem run_site_of {n dst : Nat} {g : Call} {alloc helper : Schema.Stmt}
    (h : interpret p = some q) (ba : binding p alloc = some (allocPlan n dst))
    (bh : binding p helper = some (g.plan dst)) (oracle : Heap.Oracle) :
    runSite p alloc helper g oracle n = g.step oracle n dst alloc.site := by
  have call := Forest.ordinary_binding bh (by change (5 : Nat) ≠ 8; decide)
  have same : invoke p (g.plan dst) = Chain.invoke (g.plan dst) := by
    funext t
    simp only [invoke,Chain.invoke,Call.plan,funext (run_put h)]
  funext s cursor
  simp [runSite,Call.step,ba,call,same,allocPlan]

def Shape.replay (q : Shape) (p : Schema.Program) (oracle : Heap.Oracle) (fuel : Nat) : Action :=
  match callSites p with
  | [a,b,c,d] => q.nested (runSite p a b q.yes oracle q.sizes.length)
      (runSite p c d q.no oracle q.sizes.length) fuel
  | _ => fun _ _ => none

theorem replay_fn (h : interpret p = some q) (link : Connected p q) :
    q.replay p = q.run := by
  unfold Connected Shape.plans at link
  obtain ⟨a,_,ha,first,tail⟩ := List.map_eq_cons_iff.mp link
  obtain ⟨b,_,hb,second,tail⟩ := List.map_eq_cons_iff.mp tail
  obtain ⟨c,_,hc,third,tail⟩ := List.map_eq_cons_iff.mp tail
  obtain ⟨d,hd,fourth⟩ := List.map_eq_singleton_iff.mp tail
  obtain ⟨sa,ba⟩ := Prod.mk.inj first
  obtain ⟨_,bb⟩ := Prod.mk.inj second
  obtain ⟨sc,bc⟩ := Prod.mk.inj third
  obtain ⟨_,bd⟩ := Prod.mk.inj fourth
  funext oracle fuel
  simp only [Shape.replay,Shape.run,ha,hb,hc,hd,run_site_of h ba bb,run_site_of h bc bd,sa,sc]

end Makoto.S1.Grid
