import ForestDecode
import ForestRunCode
import ChainHelper

/-! Replay the allocator and helper plans read from the checked Core.
Static plans are split across the two arms and the continuation, while
the dynamic allocation cursor advances only on the taken path. -/
namespace Makoto.S1.Forest

variable {p : Schema.Program} {q : Shape} {ss : List Schema.Stmt} {c : Code}
  {n dst site : Nat}

theorem run_put (h : interpret p = some q) (s : Frame) : Chain.runAt p 5 s = Chain.put s := by
  obtain ⟨a,b,c,d,e,f,g,i,body⟩ := put_body h
  unfold Chain.runAt
  rw [body]
  simp [Chain.runBody]
  rfl

private def invoke (p : Schema.Program) (plan : Mixed.Plan) (s : Frame) : Option Frame := do
  let (saved,input) ← Mixed.prepare s plan
  let out ← Chain.runAt p plan.id input
  Mixed.finish plan saved out .unit

def runSite (p : Schema.Program) (alloc helper : Schema.Stmt) (g : Call)
    (oracle : Heap.Oracle) (src : Nat) (s : Frame) (cursor : Nat) : Option (Frame × Nat) := do
  let plan ← binding p alloc
  let dst ← plan.dst
  let ((grant,t),next) ← Chain.runBox plan dst s oracle cursor
  if grant then
    let checked ← g.ranges alloc.site src dst t
    let call ← Mixed.atCall p helper
    return (← invoke p call checked,next)
  return (t,next)

theorem run_site_of {g : Call} {alloc helper : Schema.Stmt} (h : interpret p = some q)
    (ba : binding p alloc = some (allocPlan n dst))
    (bh : binding p helper = some (g.plan dst)) (oracle : Heap.Oracle)
    (src : Nat) (s : Frame) (cursor : Nat) :
    runSite p alloc helper g oracle src s cursor = g.step oracle n src dst alloc.site s cursor := by
  have call := ordinary_binding bh (by change (5 : Nat) ≠ 8; decide)
  have same : invoke p (g.plan dst) = Chain.invoke (g.plan dst) := by
    funext t
    simp only [invoke,Chain.invoke,Call.plan,funext (run_put h)]
  simp [runSite,Call.step,ba,call,same,allocPlan]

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

private def Code.replay (p : Schema.Program) (oracle : Heap.Oracle) (n src : Nat) :
    Code → Nat → Nat → List Schema.Stmt → Action
  | .done,_,_,[],s,cursor => some (s,cursor)
  | .call g more,dst,site,alloc::helper::rest,s,cursor => do
    guard (alloc.site == site && helper.site == site+11)
    let (t,next) ← runSite p alloc helper g oracle src s cursor
    more.replay p oracle n src (dst+14) (site+12) rest t next
  | .branch limit y z more,dst,site,ss,s,cursor =>
    let left := y.plans n (dst+1) (site+2)
    let right := z.plans n (dst+1+y.slots) (site+2+y.sites)
    let arms := ss.take (left ++ right).length
    Forest.branch src dst site limit
      (y.replay p oracle n src (dst+1) (site+2) (arms.take left.length))
      (z.replay p oracle n src (dst+1+y.slots) (site+2+y.sites) (arms.drop left.length))
      (more.replay p oracle n src (dst+1+y.slots+z.slots) (site+2+y.sites+z.sites)
        (ss.drop (left ++ right).length)) s cursor
  | _,_,_,_,_,_ => none

private theorem Code.replay_eq (h : interpret p = some q)
    (link : Aligned p ss (c.plans n dst site)) (oracle : Heap.Oracle) (src : Nat) :
    c.replay p oracle n src dst site ss = c.run oracle n src dst site := by
  induction c generalizing ss dst site with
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
    have next := ih (dst := dst+14) (site := site+12) left
    funext s cursor
    simp [replay,run,here,there,run_site_of h grant put,next,guard]
  | branch limit y z more a b d =>
    rw [plans] at link
    obtain ⟨arms,rest⟩ := link.split
    obtain ⟨yes,no⟩ := arms.split
    funext s cursor
    simp only [replay,run,a yes,b no,d rest]

def Shape.replay (q : Shape) (p : Schema.Program) (oracle : Heap.Oracle)
    (fuel : Nat) (s : Frame) (cursor : Nat) : Option (Frame × Nat) :=
  let n := q.sizes.length
  let ss := callSites p
  match q.form with
  | .straight _ => q.code.replay p oracle n n (n+2) 0 ss s cursor
  | .loop .. => do
    let t ← (execute ⟨6,0⟩ s (.bind (n+2) (.use (.copy n)))).toOption
    loopBody (q.code.replay p oracle n (n+2) (n+5) 5 ss) n fuel t cursor
  | .recur _ => do
    let count := (q.code.plans n (n+4) 3).length
    let [stmt] := ss.drop count | none
    guard (stmt.site == 3+q.code.sites)
    let plan ← Mixed.atCall p stmt
    recurse (q.code.replay p oracle n (n+3) (n+4) 3 (ss.take count)) plan n fuel s cursor

theorem replay_eq (h : interpret p = some q) (link : Connected p q) (oracle : Heap.Oracle)
    (fuel : Nat) (s : Frame) (cursor : Nat) :
    q.replay p oracle fuel s cursor = q.run oracle fuel s cursor := by
  unfold Connected Shape.plans at link
  unfold Shape.replay Shape.run
  let n := q.sizes.length
  cases form : q.form with
  | straight _ =>
    rw [form] at link
    change Aligned p (callSites p) (q.code.plans n (n+2) 0) at link
    exact congrFun (congrFun (Code.replay_eq h link oracle n) s) cursor
  | loop _ _ =>
    rw [form] at link
    change Aligned p (callSites p) (q.code.plans n (n+5) 5) at link
    dsimp only [n] at link
    simp only [Code.replay_eq h link]
  | recur _ =>
    rw [form] at link
    change Aligned p (callSites p) (q.code.plans n (n+4) 3 ++ [(3+q.code.sites,recPlan n)]) at link
    dsimp only [n] at link
    obtain ⟨body,last⟩ := link.split
    obtain ⟨stmt,ss,hit⟩ := List.map_eq_singleton_iff.mp last
    obtain ⟨loc,plan⟩ := Prod.mk.inj hit
    have recCall := ordinary_binding (plan := recPlan q.sizes.length) plan
      (by change (6 : Nat) ≠ 8; decide)
    simp [ss,loc,recCall,guard,Code.replay_eq h body]

theorem replay_fn (h : interpret p = some q) (link : Connected p q) : q.replay p = q.run := by
  funext oracle fuel s cursor
  exact replay_eq h link oracle fuel s cursor

end Makoto.S1.Forest
