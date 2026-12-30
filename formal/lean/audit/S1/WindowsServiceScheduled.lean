import WindowsServiceEntry
import HostGrantedCoreScheduled

/-! Begin with the decoded program and a caller. The ordinary outcome or
    scheduler handoff is computed by the combined dispatcher. No witness
    for replies, grant decisions or the switch to scheduling is needed. -/
namespace Makoto.S1.WindowsSource.EchoLaunch
open Schema Raw.Full Raw.Full.Goal HostLive HostLive.StaticFlow.CellStep
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Coverage.Transcript.Startup
open Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Passage.Frontier.ListenerSteps.Balance
open WindowsPair WindowsMeaning Carriers Carriers.Live
open NativeProof EvidenceReplay
open HostReserve.VC (actual)
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable {bs : List UInt8} {p : Schema.Program} {t : Packet} {ids : List Nat} {fid : Nat}
    {r : WindowsMeaning.Table}

open Handles.Metered
variable {obs : Machine.Obs} {a : HostBox.Request obs}

def Continued (p : Schema.Program) (a : HostBox.Request obs) :
    Constructor.Entry.Dispatch.Result obs → Prop
  | .ordinary (.rejected why ..) => why = .limit
  | .ordinary (.success ans) => ∃ f, p.fns[10]? = some f ∧
      Constructor.Entry.Dispatch.Rules.Restored p f a ans
  | .handoff w =>
    ∀ (pick : Profiles.Policy) (minimum slice : Nat), 19 ≤ slice →
      let driver := current p pick minimum slice Raw.EchoBudget.worker a
      (∀ z, Tasks.Reachable driver (Tasks.initial 10 w) z → JobSafe driver z) ∧
      ∀ u, Tasks.Reachable driver (Tasks.initial 10 w) (.running u) →
        (∃ out, Tasks.Reachable driver (.running u) (.exit out)) ∨
        ∃ states choose, Tasks.Fair.Schedule driver u states choose ∧
          Tasks.Fair.WeaklyFair driver states choose

def Safe (bs : List UInt8) (p : Schema.Program) (ids : List Nat) (fid : Nat) :=
  ∀ i ∈ ids, i = fid ∧ i = 10 ∧
    ∀ (obs : Machine.Obs) b fuel next world input o (tape : Machine.Tape obs),
      let a := actual ⟨i,[],b,fuel,next,world,input⟩ o tape
      Started bs p a ∧ Continued p a (Constructor.Entry.Dispatch.read bs a)

theorem started (ok : Established bs p t [10] 10 r) (id : a.fid = 10) (args : a.args = []) :
    Started bs p a := by
  obtain ⟨read,_,goals⟩ := CoreOnly.resized ok (slice := 19) (Nat.le_refl _)
  have valid := (WindowsPair.correct read).2.2.2 goals (fun _ _ => false) 0
  exact beginAt (CoreOnly.support ok (slice := 19) (Nat.le_refl _)).1 valid id args

theorem combined (ok : Established bs p t [10] 10 r) (id : a.fid = 10) (args : a.args = []) :
    Started bs p a ∧ Continued p a (Constructor.Entry.Dispatch.read bs a) := by
  have initial := started ok id args
  refine ⟨initial,?_⟩
  cases event : Constructor.Entry.Dispatch.read bs a with
  | handoff w =>
    intro pick minimum slice wide
    exact ⟨CoreOnly.everyAnswer ok wide id args event,
      fun _ reached => CoreOnly.everyTurn ok wide id args event reached⟩
  | ordinary out =>
    cases out with
    | rejected e i ticks => exact initial.2.1 _ _ _ event
    | success ans =>
      obtain ⟨_,_,f,c,y,slot,_,_,_,_,last⟩ := initial
      rw [event] at last
      split at last
      · cases last
      exact ⟨f,slot,last.2.1⟩

theorem safe (ok : Established bs p t ids fid r)
    (partition : ids = [] ∨ (ids = [10] ∧ fid = 10)) : Safe bs p ids fid := by
  intro i mem
  rcases partition with rfl | ⟨rfl,rfl⟩
  · contradiction
  obtain rfl : i = 10 := List.mem_singleton.mp mem
  exact ⟨rfl,rfl,fun _ _ _ _ _ _ _ _ => combined ok rfl rfl⟩

#print axioms started
#print axioms combined
#print axioms safe
end Makoto.S1.WindowsSource.EchoLaunch
