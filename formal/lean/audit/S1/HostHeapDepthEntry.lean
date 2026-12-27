import HostHeapDepthProof
import HostHeapLarger

/-! The two resource comparisons apply to the original source promises,
    which observe neither available stack space nor unused allocation stock. -/
namespace Makoto.S1.HostReserve.VC.Depth
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {p : Schema.Program} {a : Input} {obs : Obs} {post : Contract} {d : Nat}

def atDepth (a : Input) (d : Nat) : Input := {a with budget := {a.budget with depth := d}}

theorem entry (decl : Bridge.declarations p = true) (hosts : GateRaw.Drive.bodyless p = true)
    (postOk : ∀ f, respects (post p f)) (pos : 0 < a.budget.depth) (le : a.budget.depth ≤ d) :
    (conditions p a obs false post → conditions p (atDepth a d) obs false post) ∧
    (conditions p (atDepth a d) obs true post → conditions p a obs true post) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  let t := atDepth a (a.budget.depth+k)
  have booted : ∀ f m, boot t f m = expand k (boot a f m) := by
    intro f m
    have height : a.budget.depth+k-1 = a.budget.depth-1+k := by omega
    simp only [boot,t,atDepth,Calls.boot,expand,boost,visible,Calls.State.acts,height]
  constructor
  · rintro ⟨_,f,c,m,idx,start,prep,proof⟩
    refine ⟨show 0 < a.budget.depth+k by omega,f,c,m,idx,start,prep,?_⟩
    rw [booted]
    exact (transfer decl hosts (postOk f) (s := boot a f m) (Calls.bootSynced pos start)).1 proof
  · rintro ⟨_,f,c,m,idx,start,prep,proof⟩
    refine ⟨pos,f,c,m,idx,start,prep,?_⟩
    rw [booted] at proof
    exact (transfer decl hosts (postOk f) (s := boot a f m) (k := k) (Calls.bootSynced pos start)).2 proof

theorem observed (ok : ∀ f, respects (post p f)) :
    ∀ f, respects (Bound.visiblePost post p f) := by
  intro f k c s v
  exact ok f k c {s with stock := []} v

theorem promises [Raw.Full.Goal.Meaning] (args : List Full.Value) :
    ∀ f, respects (Package.promises args p f) := by
  intro f k c s v
  exact Iff.rfl

/-- A sufficient step and depth pair discharges all actual budgets.
    Under smaller allowances an explicit limit is permitted. -/
theorem rectangle (decl : Bridge.declarations p = true) (hosts : GateRaw.Drive.bodyless p = true)
    (stable : ∀ f, respects (post p f))
    (ok : Package.goals p a obs false post) (b : Budget) (pos : 0 < b.depth) :
    let target := {a with budget := b}
    Bound.verified p target obs true post ∧
      (a.budget.depth ≤ b.depth → a.budget.steps ≤ b.steps → Bound.verified p target obs false post) := by
  obtain ⟨safe,_⟩ := Bound.sufficient (a := a) (post := post) ok
  by_cases largerDepth : a.budget.depth ≤ b.depth
  · have deep : Package.goals p (atDepth a b.depth) obs false post :=
      (entry (a := Bound.atFuel a (Bound.threshold a.budget)) (obs := obs) decl hosts
        (observed stable) ok.1 largerDepth).1 ok
    have both := Bound.sufficient (a := atDepth a b.depth) (post := post) deep
    exact ⟨both.1 b.steps,fun _ h => both.2 b.steps h⟩
  · refine ⟨Bound.exactCheck.mp ?_,fun h => (largerDepth h).elim⟩
    let small := {a with budget := b}
    apply (entry (a := Bound.atFuel small (Bound.threshold b)) (d := a.budget.depth)
      decl hosts (observed stable) pos (Nat.le_of_lt (Nat.lt_of_not_ge largerDepth))).2
    exact Bound.exactCheck.mpr (safe b.steps)

end Makoto.S1.HostReserve.VC.Depth
