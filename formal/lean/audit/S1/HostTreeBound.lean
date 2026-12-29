import HostValueTree
import HostLeafBound

/-! Each path within an ordinary conditional body fits its computed cost.
    A tail can run after either branch. The extra unit charged to that
    tail covers popping the completed branch window. -/
namespace Makoto.S1.HostLive.StaticFlow.Sequence
open Schema Raw Full Goal
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

variable [Meaning] {p : Schema.Program} {g : Func} {code : Block}
  {x : Window} {s : Store} {d : Full.Change} {spine : Raw.Spine Window} {N : Nat}

private theorem nextPlan {k : StmtKind} {site : Nat} {sp : Schema.Span}
    (p : Schema.Program) (kind : localOp k = true)
    (ran : Calls.inside g s k = .ok d) :
    Raw.plan p d.advice ⟨k,site,sp⟩ = .next := by
  have calm := Goal.calm p ran
  cases k <;> try contradiction
  all_goals simp [Raw.plan,Raw.atom,calm.2.1,calm.2.2]

private theorem boundTree (ok : valueTree code = true) (atCode : machine.rest x = code)
    (tail : ∀ t, Bound p g spine t N) :
    Bound p g (.block x :: spine) s (treeCost code (N+1)) := by
  induction code using valueTree.induct generalizing x s spine N with
  | case1 =>
    rw [treeCost,Bound]
    intro d _ _ _ c b top _ _
    have eq := machine.current x
    rw [atCode,uncons] at eq
    have miss := Option.map_eq_none_iff.mp eq
    simp only [Raw.step,top,Raw.dispatch,miss,Raw.fetch,Raw.moving,Raw.Config.set]
    exact tail _
  | case2 o site span xs =>
    obtain ⟨_,found,_⟩ := unroll atCode
    rw [treeCost,Bound]
    intro d ran none _ _ _ _ _ _
    simp only [Goal.effect,effectAt,found] at ran
    change Calls.inside g s (.Return o) = .ok d at ran
    cases o <;> simp only [Calls.inside,Full.perform,bindOk,mustOk,pureOk,Prod.exists] at ran
    all_goals obtain ⟨_,_,_,rfl⟩ := ran; contradiction
  | case3 op yes no site span xs left right ih =>
    obtain ⟨y,found,after⟩ := unroll atCode
    simp only [valueTree,Bool.and_eq_true] at ok
    have next : ∀ t, Bound p g (.block y :: spine) t (treeCost xs (N+1)) :=
      fun _ => ih ok.2 after tail
    rw [treeCost,Bound]
    intro d ran none _ c b top fresh _
    simp only [Goal.effect,effectAt,found] at ran
    change Calls.inside g s (.If op yes no) = .ok d at ran
    have calm := Goal.calm p ran
    rw [Static.fetched' top found (Goal.ticking fresh top found) calm.1]
    simp only [Raw.plan,calm.2.1,Bool.false_eq_true,if_false]
    split
    · exact Bound.mono (left ok.1.1 (machine.init yes) next) (Nat.le_max_left _ _)
    · exact Bound.mono (right ok.1.2 (machine.init no) next) (Nat.le_max_right _ _)
  | case4 k site span xs noRet noIf ih =>
    obtain ⟨y,found,after⟩ := unroll atCode
    rw [valueTree.eq_4 _ _ _ _ noRet noIf,Bool.and_eq_true] at ok
    rw [treeCost.eq_4 (N+1) ⟨k,site,span⟩ xs
      (fun _ _ _ eq => noRet _ (congrArg Stmt.kind eq))
      (fun _ _ _ _ _ eq => noIf _ _ _ (congrArg Stmt.kind eq)),Bound]
    intro d ran none _ c b top fresh _
    simp only [Goal.effect,effectAt,found] at ran
    change Calls.inside g s k = .ok d at ran
    rw [Static.fetched' top found (Goal.ticking fresh top found) (Goal.calm p ran).1,
      nextPlan p ok.1 ran]
    exact ih ok.2 after tail

theorem treeBound (p : Schema.Program) (g : Func) (s : Store) (ok : valueTree code = true) :
    Bound p g [.block (machine.start code)] s (valueCost code) := by
  apply boundTree (N := 1) ok (machine.init code)
  intro t
  rw [Bound]
  intro d ran
  contradiction

theorem pairBound (ok : valueTree code = true) (size : valueCost code = N) :
    ∀ a b, Goal.Suits p g [a,b] → Goal.Requires p g [a,b] →
      Bound p g [.block (machine.start code)] (Goal.loaded g [a,b]) N := by
  intro a b _ _
  rw [← size]
  exact treeBound p g _ ok

end Makoto.S1.HostLive.StaticFlow.Sequence
