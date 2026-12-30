import HostTypedQuotaBranch
import HostTaskRecurring

/-! No infinite trace starts with an unbounded response and then
    counts down. Yet there is no uniform bound. In contrast, a checked
    renewable counter takes one step forever. -/
namespace Makoto.S1.Tasks.Duration
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Unbounded

theorem after (t : Point) (step : Step machine (atFrame none) t) :
    Limited machine (· = 0) t := by
  obtain ⟨n,rfl⟩ := response.mp step
  exact ⟨n+1,time.mpr (Nat.lt_succ_self _)⟩

theorem noneForever : ¬ Runs machine (atFrame none) := by
  rintro ⟨trace,first,path⟩
  have step := path 0
  rw [first] at step
  exact stops (after _ step) ⟨fun j => trace (j+1),rfl,fun j => path (j+1)⟩

theorem safe : Safe machine (· = 0) (atFrame none) := by
  intro t path
  have casesAt : t = atFrame none ∨ Limited machine (· = 0) t := by
    induction path with
    | refl => exact .inl rfl
    | step _ step ih =>
      rcases ih with rfl|prior
      · exact .inr (after _ step)
      exact .inr (limits prior step)
  rcases casesAt with rfl|done
  · exact ⟨_,response.mpr ⟨0,rfl⟩⟩
  exact correct done _ .refl

theorem never : ¬ Limited machine (· = 0) (atFrame none) := by
  rintro ⟨k,done⟩
  cases k with
  | zero => contradiction
  | succ k =>
    have step : Step machine (atFrame none) (atFrame (some k)) := response.mpr ⟨k,rfl⟩
    exact Nat.lt_irrefl k (time.mp (done.2 _ step))

theorem refused : ¬ Choice machine (· = 0) (atFrame none) :=
  fun h => never ((criterion h).mpr ⟨safe,noneForever⟩)

theorem missing {pass : Nat → Bool} {cut : Pool Frame Nat → Bool}
    (b : Selection.Terminal.Search.Answers Frame Nat Nat)
    (exactly : Selection.Terminal.Search.Exact machine b)
    (closed : Selection.Terminal.Search.Renew.Closed machine b pass cut)
    (n : Nat) :
    Selection.Terminal.Search.Renew.segment machine b pass cut n (atFrame none) ≠ some true :=
  fun h => refused (checkedChoice exactly closed (Selection.Terminal.Search.Renew.renew closed
    (Selection.Terminal.Search.start 0 none) h))

#print axioms after
#print axioms noneForever
#print axioms safe
#print axioms never
#print axioms refused
#print axioms missing
end Unbounded

open Selection.Terminal.Search

theorem counterRuns : Runs Renew.Counter.machine (initial 0 0) := by
  have ready := Renew.renew Renew.Counter.restarts (start 0 0) (n := 1) rfl
  have legal : Safe Renew.Counter.machine (fun _ => True) (initial 0 0) := by
    intro t run
    obtain ⟨_,branch⟩ := Renew.Counter.runs run
    rcases branch with ⟨v,rfl,_⟩|⟨z,step⟩
    · trivial
    cases step with
    | schedule live fire => exact ⟨_,.schedule live fire⟩
  exact endless (checkedChoice exactClosed Renew.Counter.restarts ready) legal
    (fun ⟨n,ok⟩ => Renew.Counter.unbounded (tag := 0) (q := 0) (r :=
      ⟨Table.empty.push (.live 0 0),Table.empty⟩) rfl n ok)

#print axioms counterRuns
end Makoto.S1.Tasks.Duration
