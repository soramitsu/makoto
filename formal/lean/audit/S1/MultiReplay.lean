import MultiHelper
import MultiRun

/-! Replay every caller site with the statement read from Core. A guard
consumes its entire source interval even along the skipped edge. Loops
reuse the same statements at every iteration, and a recursive entry uses
the final statement's own mixed call plan. -/
namespace Makoto.S1.Multi

private def Aligned (p : Schema.Program) (ss : List Schema.Stmt) (plans : List (Nat × Mixed.Plan)) :=
  ss.map (fun s => (s.site,Mixed.atCall p s)) = plans.map (fun c => (c.1,some c.2))

variable {p : Schema.Program} {q : Shape} {c : Code} {ss : List Schema.Stmt}
    {src site dst : Nat}

private theorem Aligned.split {a b : List (Nat × Mixed.Plan)}
    (link : Aligned p ss (a ++ b)) :
    Aligned p (ss.take a.length) a ∧ Aligned p (ss.drop a.length) b := by
  unfold Aligned at *
  rw [List.map_append] at link
  rw [List.map_take,List.map_drop,link]
  let f := fun c : Nat × Mixed.Plan => (c.1,some c.2)
  rw [← List.length_map (as := a) f]
  exact ⟨List.take_left,List.drop_left⟩

private def Code.replay (p : Schema.Program) (src : Nat) :
    Code → Nat → Nat → List Schema.Stmt → Frame → Option Frame
  | .done,_,_,[],s => some s
  | .call _ fixed more,site,dst,stmt :: rest,s => do
    _root_.guard (stmt.site == site+2)
    let t ← runSite p stmt fixed site src s
    more.replay p src (site+3) (dst+2) rest t
  | .guard cap yes more,site,dst,ss,s => do
    let n := (yes.calls (dst+1) (site+2)).length
    let t ← (execute ⟨6,site⟩ s
      (.bind dst (.binary .lt (.copy src) (.const (.num .usize cap))))).toOption
    let u ← if ← (Dynamic.flagAt (site+1) t dst).toOption then
      yes.replay p src (site+2) (dst+1) (ss.take n) t
    else some t
    more.replay p src (site+2+yes.sites) (dst+1+yes.temps) (ss.drop n) u
  | _,_,_,_,_ => none

private theorem Code.replay_eq (h : interpret p = some q)
    (link : Aligned p ss (c.calls dst site)) :
    c.replay p src site dst ss = c.run src site dst := by
  induction c generalizing site dst ss with
  | done =>
    have empty : ss = [] := List.map_eq_nil_iff.mp link
    subst ss
    funext s
    rfl
  | call rev fixed more ih =>
    obtain ⟨stmt,rest,rfl,pair,tail⟩ := List.map_eq_cons_iff.mp link
    obtain ⟨loc,plan⟩ := Prod.mk.inj pair
    have next := ih (site := site+3) (dst := dst+2) (ss := rest) tail
    funext s
    simp [replay,run,loc,run_site_of h plan,next,_root_.guard]
  | guard cap yes more ihYes ihMore =>
    rw [calls] at link
    obtain ⟨yesLink,moreLink⟩ := link.split
    funext s
    simp only [replay,run,ihYes yesLink,ihMore moreLink]

private def repeatBody (body : Frame → Option Frame) (delta : Nat) : Nat → Frame → Option Frame
  | 0,_ => none
  | fuel+1,s => do
    let t ← (execute ⟨6,2⟩ s (.bind 5 (.binary .gt (.copy 4) (.const (.num .usize 0))))).toOption
    if ← (Dynamic.flagAt 1 t 5).toOption then
      let u ← (execute ⟨6,3⟩ t
        (.bind 6 (.binary .sub (.copy 4) (.const (.num .usize delta))))).toOption
      let v ← (execute ⟨6,4⟩ u (.assign ⟨4,[]⟩ (.copy 6))).toOption
      repeatBody body delta fuel (← body v)
    else return t

private def recurse (body : Frame → Option Frame) (plan : Mixed.Plan) (delta : Nat) :
    Nat → Frame → Option Frame
  | 0,_ => none
  | fuel+1,s => do
    let t ← (execute ⟨6,0⟩ s (.bind 4 (.binary .gt (.copy 2) (.const (.num .usize 0))))).toOption
    if ← (Dynamic.flagAt 1 t 4).toOption then
      let u ← (execute ⟨6,2⟩ t
        (.bind 5 (.binary .sub (.copy 2) (.const (.num .usize delta))))).toOption
      let v ← body u
      let (saved,input) ← Mixed.prepare v plan
      let out ← recurse body plan delta fuel input
      Mixed.finish plan saved out .unit
    else return t

private theorem repeat_eq (c : Code) (d fuel : Nat) :
    repeatBody (c.run 4 5 7) d fuel = c.rounds d fuel := by
  induction fuel with
  | zero => funext s; rfl
  | succ fuel ih => funext s; simp only [repeatBody,Code.rounds,ih]

private theorem recurse_eq (c : Code) (d fuel : Nat) :
    recurse (c.run 5 3 6) recPlan d fuel = c.descent d fuel := by
  induction fuel with
  | zero => funext s; rfl
  | succ fuel ih => funext s; simp only [recurse,Code.descent,ih]

def Shape.replay (q : Shape) (p : Schema.Program) (s : Frame) (fuel : Nat) : Option Frame :=
  let ss := callSites p
  match q.form with
  | .branch l => do
    let t ← (execute ⟨6,0⟩ s (.bind 4 (.binary .lt (.copy 2) (.const (.num .usize l))))).toOption
    if ← (Dynamic.flagAt 1 t 4).toOption then q.code.replay p 2 2 5 ss t else return t
  | .loop _ _ d => do
    let t ← (execute ⟨6,0⟩ s (.bind 4 (.use (.copy 2)))).toOption
    repeatBody (q.code.replay p 4 5 7 ss) d fuel t
  | .recur _ d => do
    let n := (q.code.calls 6 3).length
    let [stmt] := ss.drop n | none
    guard (stmt.site == 3+q.code.sites)
    let plan ← Mixed.atCall p stmt
    recurse (q.code.replay p 5 3 6 (ss.take n)) plan d fuel s

theorem replay_eq (h : interpret p = some q) (link : Connected p q) (s : Frame) (fuel : Nat) :
    q.replay p s fuel = q.run s fuel := by
  unfold Connected Shape.calls at link
  unfold Shape.replay Shape.run
  cases form : q.form with
  | branch l =>
    rw [form] at link
    change Aligned p (callSites p) (q.code.calls 5 2 ++ []) at link
    rw [List.append_nil] at link
    simp only [Code.guarded,Code.replay_eq h link]
  | loop l v d =>
    rw [form] at link
    change Aligned p (callSites p) (q.code.calls 7 5 ++ []) at link
    rw [List.append_nil] at link
    simp only [Code.replay_eq h link,repeat_eq]
  | recur l d =>
    rw [form] at link
    change Aligned p (callSites p) (q.code.calls 6 3 ++ [(3+q.code.sites,recPlan)]) at link
    obtain ⟨body,last⟩ := link.split
    obtain ⟨stmt,ss,hit⟩ := List.map_eq_singleton_iff.mp last
    obtain ⟨loc,plan⟩ := Prod.mk.inj hit
    simp [ss,loc,plan,guard,Code.replay_eq h body,recurse_eq]

end Makoto.S1.Multi
