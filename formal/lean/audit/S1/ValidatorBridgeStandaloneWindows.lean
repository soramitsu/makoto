import ValidatorBridgeStandaloneControl
import HostGrantedCoreAll

/-! An executable has two distinct routes. Direct entries require
    whole coverage. A checked service can discharge its own startup
    and task boundary without granting unrestricted external access to
    any omitted function. -/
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

def Service (bs : List UInt8) (p : Schema.Program) : Prop :=
  (∃ s, Cooperative.Network.Typed.Detach.Opening p s) ∧
  ∀ (obs : Machine.Obs) (req : HostBox.Request obs) w, req.fid = 10 → req.args = [] →
    StaticFlow.CellStep.Constructor.Entry.Dispatch.read bs req = .handoff w →
    ∀ (pick : Profiles.Policy) minimum slice, 19 ≤ slice →
      let driver := Metered.current p pick minimum slice EchoBudget.worker req
      ∀ z, Tasks.Reachable driver (Tasks.initial 10 w) z → JobSafe driver z

def Direct (a : Audit) (fid : Nat) :=
  ∃ x, ∀ b : Budget, 0 < b.depth → a.beginAt fid [] b = some x ∧
    ∀ input, SafeAt a.program x.fn b x.control (Calls.boot x.fn fid x.store b input) a.scope

def launch (bs : List UInt8) (a : Audit) (fid : Nat) : Bool :=
  if a.omitted.isEmpty then (a.beginAt fid [] ⟨0,1⟩).isSome
  else decide (a.omitted = [7,10,14] ∧ fid = 10) &&
    (Goal.Carriers.Live.windows bs).any fun v => decide (v.2.2.1 = [10] ∧ v.2.2.2.1 = 10)

def check (bs : List UInt8) (fuel depth : Nat) : Option (Audit × Nat) := do
  let a ← inspect bs fuel false
  let fid ← a.control depth
  guard (launch bs a fid)
  return (a,fid)

variable {bs : List UInt8} {p : Schema.Program} {a : Audit} {fid fuel depth : Nat}
    {t : Packet} {r : Goal.WindowsMeaning.Table}

theorem service (judged : Established bs p t [10] 10 r) : Service bs p := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,frames,_⟩ := Established.package judged
  rcases frames with ⟨bad,_⟩|⟨_,_,opening,_⟩
  · contradiction
  refine ⟨opening,?_⟩
  intro obs req w id args hit pick minimum slice wide
  exact Metered.CoreOnly.everyAnswer judged wide id args hit

theorem checked (ok : check bs fuel depth = some (a,fid)) :
    inspect bs fuel false = some a ∧ a.program.entry = some fid ∧
    a.control depth = some fid ∧
    ((a.omitted = [] ∧ Direct a fid) ∨
      (a.omitted = [7,10,14] ∧ fid = 10 ∧ Service bs a.program)) := by
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨a,pass,fid,control,_,gate,rfl,rfl⟩ := ok
  refine ⟨pass,(controlChecked pass control).1,control,?_⟩
  unfold launch at gate
  split at gate
  · exact .inl ⟨List.isEmpty_iff.mp (by assumption),first pass gate⟩
  simp only [Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true,Prod.exists] at gate
  obtain ⟨⟨missing,entry⟩,q,packet,ids,i,table,replay,rfl,rfl⟩ := gate
  have judged := established replay
  obtain ⟨same,_⟩ := Established.package judged
  have unique := (Standalone.source pass).2.1
  have eq := (unique q).mp ((same q).mpr rfl)
  subst q
  exact .inr ⟨missing,entry,service judged⟩

#print axioms service
#print axioms checked
end Makoto.S1.ValidatorBridge.Flow.Joins.Standalone
