import BlendDecode
import BlendRunCode
import ForestReplay

/-! Replay each decoded allocator and helper with its actual plan.
Loop bodies use the checked sum as index. The continuation restores the
enclosing index, and a guard uses the live frame left by earlier calls. -/
namespace Makoto.S1.Blend
open Forest (Action binding callSites allocPlan runSite)

variable {p : Schema.Program} {q : Shape} {ss : List Schema.Stmt} {c : Code}
  {n src dst site : Nat}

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

theorem run_site_of {g : Forest.Call} {alloc helper : Schema.Stmt} (h : interpret p = some q)
    (ba : binding p alloc = some (allocPlan n dst))
    (bh : binding p helper = some (g.plan dst)) (oracle : Heap.Oracle)
    (src : Nat) (s : Frame) (cursor : Nat) :
    runSite p alloc helper g oracle src s cursor = g.step oracle n src dst alloc.site s cursor := by
  have call := Forest.ordinary_binding bh (by change (5 : Nat) ≠ 8; decide)
  let invoke := fun (plan : Mixed.Plan) (t : Frame) => do
    let (saved,input) ← Mixed.prepare t plan
    let out ← Chain.runAt p plan.id input
    Mixed.finish plan saved out .unit
  have same : Chain.invoke (g.plan dst) = invoke (g.plan dst) := by
    funext t
    simp only [invoke,Chain.invoke,Forest.Call.plan,funext (run_put h)]
  simp only [runSite,Forest.Call.step,ba,call,same,allocPlan]
  rfl

private def Aligned (p : Schema.Program) (ss : List Schema.Stmt) (ps : List (Nat × Mixed.Plan)) :=
  ss.map (fun s => (s.site,binding p s)) = ps.map (fun c => (c.1,some c.2))

private theorem Aligned.split {a b : List (Nat × Mixed.Plan)}
    (link : Aligned p ss (a ++ b)) :
    Aligned p (ss.take a.length) a ∧ Aligned p (ss.drop a.length) b := by
  unfold Aligned at *
  rw [List.map_append] at link
  rw [List.map_take,List.map_drop,link]
  let f := fun c : Nat × Mixed.Plan => (c.1,some c.2)
  rw [← List.length_map (as := a) f]
  exact ⟨List.take_left,List.drop_left⟩

private def Code.replay (p : Schema.Program) (oracle : Heap.Oracle) (n fuel : Nat) :
    Code → Nat → Nat → Nat → List Schema.Stmt → Action
  | .done,_,_,_,[],s,cursor => some (s,cursor)
  | .call g more,src,dst,site,alloc::helper::rest,s,cursor => do
    guard (alloc.site == site && helper.site == site+11)
    let (t,next) ← runSite p alloc helper g oracle src s cursor
    more.replay p oracle n fuel src (dst+14) (site+12) rest t next
  | .loop second _ f body more,src,dst,site,ss,s,cursor => do
    let count := (body.plans n (dst+8) (site+10)).length
    let nested := body.replay p oracle n fuel (dst+7) (dst+8) (site+10) (ss.take count)
    let (t,next) ← Grid.start site (if second then n+2 else n) dst
      (scaled n f src dst site nested) fuel s cursor
    more.replay p oracle n fuel src (dst+8+body.slots) (site+10+body.sites) (ss.drop count) t next
  | .branch r o t y z more,src,dst,site,ss,s,cursor =>
    let a := (y.plans n (dst+4) (site+5)).length
    let b := (z.plans n (dst+4+y.slots) (site+5+y.sites)).length
    Dispatch.branch r o t src dst site
      (y.replay p oracle n fuel src (dst+4) (site+5) (ss.take a))
      (z.replay p oracle n fuel src (dst+4+y.slots) (site+5+y.sites) ((ss.drop a).take b))
      (more.replay p oracle n fuel src (dst+4+y.slots+z.slots) (site+5+y.sites+z.sites)
        ((ss.drop a).drop b)) s cursor
  | _,_,_,_,_,_,_ => none

private theorem Code.replay_eq (h : interpret p = some q)
    (link : Aligned p ss (c.plans n dst site)) (oracle : Heap.Oracle) (fuel src : Nat) :
    c.replay p oracle n fuel src dst site ss = c.run oracle n fuel src dst site := by
  induction c generalizing ss src dst site with
  | done =>
    have empty : ss = [] := List.map_eq_nil_iff.mp link
    subst ss
    funext s cursor
    rfl
  | call g more ih =>
    obtain ⟨alloc,mid,rfl,pair,tail⟩ := List.map_eq_cons_iff.mp link
    obtain ⟨helper,rest,rfl,other,left⟩ := List.map_eq_cons_iff.mp tail
    obtain ⟨here,grant⟩ := Prod.mk.inj pair
    obtain ⟨there,put⟩ := Prod.mk.inj other
    have next := ih (dst := dst+14) (site := site+12) left src
    funext s cursor
    simp [replay,run,here,there,run_site_of h grant put,next,guard]
  | loop second cap f body more a b =>
    rw [plans] at link
    obtain ⟨inner,rest⟩ := link.split
    funext s cursor
    simp only [replay,run,a inner (dst+7),b rest src]
  | branch _ _ _ _ _ _ a b c =>
    rw [plans] at link
    obtain ⟨left,tail⟩ := link.split
    obtain ⟨right,rest⟩ := tail.split
    funext s cursor
    simp only [replay,run,a left src,b right src,c rest src]

def Shape.replay (q : Shape) (p : Schema.Program) (oracle : Heap.Oracle) (fuel : Nat) : Action :=
  let n := q.sizes.length
  q.code.replay p oracle n fuel n (n+3+q.factors.length) 0 (callSites p)

theorem replay_fn (h : interpret p = some q) (link : Connected p q) : q.replay p = q.run := by
  funext oracle fuel
  exact Code.replay_eq (c := q.code) (dst := q.sizes.length+3+q.factors.length) (site := 0)
    (n := q.sizes.length) (ss := callSites p) h link.1 oracle fuel q.sizes.length

end Makoto.S1.Blend
