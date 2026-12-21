import ChainHelper
import ChainRun

/-! Consume an allocator statement and a helper statement for each site.
The option decides whether the helper executes. Neither outcome can
shift the following pair. The final recursive call has its own plan. -/
namespace Makoto.S1.Chain

private def Aligned (p : Schema.Program) (ss : List Schema.Stmt) (ps : List (Nat × Mixed.Plan)) :=
  ss.map (fun s => (s.site,binding p s)) = ps.map (fun c => (c.1,some c.2))

variable {p : Schema.Program} {q : Shape} {ss : List Schema.Stmt} {gs : List Call} {site dst : Nat}

private theorem Aligned.split {a b : List (Nat × Mixed.Plan)}
    (link : Aligned p ss (a ++ b)) :
    Aligned p (ss.take a.length) a ∧ Aligned p (ss.drop a.length) b := by
  unfold Aligned at *
  rw [List.map_append] at link
  rw [List.map_take,List.map_drop,link]
  let f := fun c : Nat × Mixed.Plan => (c.1,some c.2)
  rw [← List.length_map (as := a) f]
  exact ⟨List.take_left,List.drop_left⟩

private def paired (p : Schema.Program) (grant : Nat → Bool) (src : Nat) :
    List Call → Nat → List Schema.Stmt → Frame → Option Frame
  | [],_,[],s => some s
  | g::more,site,alloc::helper::rest,s => do
    guard (alloc.site == site && helper.site == site+5)
    let t ← runSite p alloc helper g site src s (grant site)
    paired p grant src more (site+6) rest t
  | _,_,_,_ => none

private theorem paired_eq (h : interpret p = some q) (link : Aligned p ss (plans gs dst site))
    (grant : Nat → Bool) (src : Nat) :
    paired p grant src gs site ss = sequence grant src gs site dst := by
  induction gs generalizing ss site dst with
  | nil =>
    have empty : ss = [] := List.map_eq_nil_iff.mp link
    subst ss
    funext s
    rfl
  | cons g gs ih =>
    obtain ⟨alloc,mid,rfl,pair,tail⟩ := List.map_eq_cons_iff.mp link
    obtain ⟨helper,rest,rfl,other,left⟩ := List.map_eq_cons_iff.mp tail
    obtain ⟨here,allocPlan⟩ := Prod.mk.inj pair
    obtain ⟨there,callPlan⟩ := Prod.mk.inj other
    have next := ih (ss := rest) (dst := dst+8) (site := site+6) left
    funext s
    simp [paired,sequence,here,there,run_site_of h allocPlan callPlan,next,guard]

private def replayAt (p : Schema.Program) (ss : List Schema.Stmt) (gs : List Call)
    (grants : Grants) (site src : Nat) (s : Frame) : Option Frame := do
  paired p (grants (← index s src)) src gs site ss s

private theorem replayAt_eq (h : interpret p = some q) (link : Aligned p ss (plans gs dst site))
    (grants : Grants) (src : Nat) :
    replayAt p ss gs grants site src = atIndex gs grants site src dst := by
  funext s
  simp only [replayAt,atIndex,paired_eq h link]

def Shape.replay (q : Shape) (p : Schema.Program) (grants : Grants) (s : Frame) (fuel : Nat) :
    Option Frame :=
  let ss := callSites p
  match q.form with
  | .branch l => guardBody (replayAt p ss q.calls grants 2 3) l s
  | .loop _ _ d => do
    let t ← (execute ⟨6,0⟩ s (.bind 5 (.use (.copy 3)))).toOption
    loopBody (replayAt p ss q.calls grants 5 5) d fuel t
  | .recur _ d => do
    let n := (Chain.plans q.calls 7 3).length
    let [stmt] := ss.drop n | none
    guard (stmt.site == 3+6*q.calls.length)
    let plan ← Mixed.atCall p stmt
    recurse (replayAt p (ss.take n) q.calls grants 3 6) plan d fuel s

theorem replay_eq (h : interpret p = some q) (link : Connected p q) (grants : Grants)
    (s : Frame) (fuel : Nat) : q.replay p grants s fuel = q.run grants s fuel := by
  unfold Connected Shape.plans at link
  unfold Shape.replay Shape.run
  cases form : q.form with
  | branch l =>
    rw [form] at link
    change Aligned p (callSites p) (plans q.calls 6 2 ++ []) at link
    rw [List.append_nil] at link
    simp only [guarded,replayAt_eq h link]
  | loop l v d =>
    rw [form] at link
    change Aligned p (callSites p) (plans q.calls 8 5 ++ []) at link
    rw [List.append_nil] at link
    simp only [rounds,replayAt_eq h link]
  | recur l d =>
    rw [form] at link
    change Aligned p (callSites p) (plans q.calls 7 3 ++ [(3+6*q.calls.length,recPlan)]) at link
    obtain ⟨body,last⟩ := link.split
    obtain ⟨stmt,ss,hit⟩ := List.map_eq_singleton_iff.mp last
    obtain ⟨loc,plan⟩ := Prod.mk.inj hit
    have recCall := ordinary_binding (plan := recPlan) plan (by decide)
    simp [ss,loc,recCall,guard,replayAt_eq h body,descent]

theorem replay_fn (h : interpret p = some q) (link : Connected p q) : q.replay p = q.run := by
  funext grants s fuel
  exact replay_eq h link grants s fuel

end Makoto.S1.Chain
