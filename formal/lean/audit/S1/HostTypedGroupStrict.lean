import HostTypedGroupNecessity
import DataRankedPhaseScan

/-! No choice of one measured parameter per declaration and a
    declaration phase can control this table. The failure follows
    from the actual equations at just three calls. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Groups.Demo
open Schema LexRank.Fixture
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 65536

def startArgs : List Image := [.int 1,.int 1]
def middleArgs : List Image := [.int 1,.int 1,.int 0]
def resetArgs : List Image := [.int 1,.int 0]
def lastArgs : List Image := [.int 0,.int 1]

theorem necessary {goal : String} {r : Ranked.Order}
    (law : Ranked.Controlled (table goal) r) :
    r.measure 0 lastArgs < r.measure 0 resetArgs ∧
    r.measure 0 resetArgs < r.measure 0 startArgs := by
  have fromFirst : (table goal).specFns[0]? = some first := rfl
  have fromSecond : (table goal).specFns[1]? = some second := rfl
  have a := required (j:=1) (xs:=startArgs) (ys:=middleArgs) law fromFirst
    (fun M => by simpa [startArgs,middleArgs] using firstBody (goal:=goal) M 1 1)
  have b := required (j:=0) (xs:=middleArgs) (ys:=resetArgs) law fromSecond
    (fun M => by simpa [middleArgs,resetArgs] using secondBody (goal:=goal) M 1 1 0)
  have c := required (j:=0) (xs:=resetArgs) (ys:=lastArgs) law fromFirst
    (fun M => by simpa [resetArgs,lastArgs] using firstBody (goal:=goal) M 1 0)
  unfold Ranked.Earlier at a b c
  omega

theorem impossible (goal : String) (u : Ranked.Phase.Schedule) :
    ¬ Ranked.Controlled (table goal) (Ranked.Phase.order (table goal) u) := by
  intro law
  obtain ⟨major,minor⟩ := necessary law
  have hit : (table goal).specFns[0]? = some first := rfl
  cases key : u.plan.key 0 with
  | zero =>
    have eq : (u.plan.rank (table goal)).measure 0 resetArgs =
        (u.plan.rank (table goal)).measure 0 startArgs := by
      simp only [Plan.rank,hit,key]
      rfl
    simp only [Phase.order,eq] at minor
    exact Nat.lt_irrefl _ minor
  | succ k =>
    have low : (u.plan.rank (table goal)).measure 0 resetArgs = 0 := by
      simp only [Plan.rank,hit,key]
      cases k with
      | zero => rfl
      | succ j =>
        simp [View.given,first,spec,resetArgs,List.lookup_cons]
        rfl
    simp only [Phase.order,low,Nat.zero_mul,Nat.zero_add] at major
    exact (Nat.not_lt_of_le (Nat.le_add_left _ _)) major

theorem noPhase (goal : String) (u : Ranked.Phase.Schedule) (n : Nat) :
    Ranked.Phase.check (table goal) u n = false := by
  cases h : Ranked.Phase.check (table goal) u n with
  | false => rfl
  | true => exact False.elim (impossible goal u (Ranked.Phase.controlled h))

#print axioms necessary
#print axioms impossible
#print axioms noPhase
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Groups.Demo
