import ValidatorBridgeStandaloneWindows
import WindowsSourceCheck

/-! A caller which has already translated or verified the bytes can keep
    the same task table. Choosing a list alone does not approve a launch.
    Both routes bind it to the original program and the declared entry. -/
namespace Makoto.S1.ValidatorBridge.Flow.Joins.Standalone
open Schema Raw Raw.Full Interprocedural HostLive
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 8192

open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript ServiceRows Startup
open Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Passage.Frontier.ListenerSteps.Balance.Handles
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Goal.Carriers.Live

open HostReserve.Projected

def candidate (a : Audit) (ids : List Nat) (fid : Nat) : Bool :=
  if a.omitted.isEmpty then (a.beginAt fid [] ⟨0,1⟩).isSome
  else decide (a.omitted = [7,10,14] ∧ fid = 10 ∧ ids = [10])

def scan (bs : List UInt8) (fuel depth : Nat) (ids : List Nat) (fid : Nat) :
    Option Audit := do
  let a ← inspect bs fuel false
  guard (a.control depth = some fid ∧ candidate a ids fid)
  return a

variable {bs : List UInt8} {p : Schema.Program} {a : Audit} {fid fuel depth : Nat}
    {t : Packet} {r : Goal.WindowsMeaning.Table} {ids : List Nat}

theorem sameDecision (done : Goal.Carriers.Live.windows bs = some (p,t,ids,fid,r)) :
    check bs fuel depth = some (a,fid) ↔ scan bs fuel depth ids fid = some a := by
  have agree (x : Audit) : launch bs x fid = candidate x ids fid := by
    unfold launch candidate
    split
    · rfl
    by_cases h : fid = 10 <;> simp [done,h]
  simp only [check,scan,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨x,pass,i,entry,_,gate,rfl,rfl⟩
    exact ⟨_,pass,(),⟨entry,(agree x).symm.trans gate⟩,rfl⟩
  rintro ⟨x,pass,_,⟨entry,gate⟩,rfl⟩
  exact ⟨_,pass,_,entry,(),(agree x).trans gate,rfl,rfl⟩

theorem reuse (judged : Established bs p t ids fid r)
    (ok : scan bs fuel depth ids fid = some a) :
    a.program = p ∧ inspect bs fuel false = some a ∧ a.control depth = some fid ∧
    ((a.omitted = [] ∧ Direct a fid) ∨
      (a.omitted = [7,10,14] ∧ fid = 10 ∧ Service bs a.program)) := by
  simp only [scan,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨a,pass,_,⟨entry,gate⟩,rfl⟩ := ok
  have same := ((Standalone.source pass).2.1 p).mp ((Established.package judged).1 p |>.mpr rfl)
  refine ⟨same.symm,pass,entry,?_⟩
  unfold candidate at gate
  split at gate
  · exact .inl ⟨List.isEmpty_iff.mp (by assumption),first pass gate⟩
  obtain ⟨missing,rfl,rfl⟩ := of_decide_eq_true gate
  subst p
  exact .inr ⟨missing,rfl,service judged⟩

theorem fromGoals (read : WindowsSource.translate bs = some (p,t,ids,fid,r))
    (claims : WindowsSource.AllGoals p t) (ok : scan bs fuel depth ids fid = some a) :
    a.program = p ∧ p.entry = some fid ∧
    ((a.omitted = [] ∧ Direct a fid) ∨
      (a.omitted = [7,10,14] ∧ fid = 10 ∧ Service bs p)) := by
  obtain ⟨same,pass,entry,choice⟩ := reuse (WindowsSource.obligations read claims).1.1 ok
  subst p
  exact ⟨rfl,(controlChecked pass entry).1,choice⟩

theorem fromVerified (ok : WindowsSource.verify bs = some (p,t,ids,fid,r)) :
    check bs fuel depth = some (a,fid) ↔ scan bs fuel depth ids fid = some a :=
  sameDecision (AllPosts.checked.mp (WindowsSource.previous ok)).1

#print axioms sameDecision
#print axioms reuse
#print axioms fromGoals
#print axioms fromVerified
end Makoto.S1.ValidatorBridge.Flow.Joins.Standalone
