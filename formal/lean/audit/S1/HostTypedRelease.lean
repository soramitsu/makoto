import HostTypedGoalWindows
import HostTypedDefsBinding
import HostTypedMainCheck

/-! One entry point for the two Windows releases. Recover the exact
    source statements and definitions, check the executable entry
    shape, and admit a service only with its constructor replay. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Mutex.Accept.Continuous
namespace Passage.Frontier.ListenerSteps.Balance
open Offset ServiceRows ServiceRows.Discharged.Binding QuestionText
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Generated
open NativeProof EvidenceReplay Ukehi
open Makoto.S1.Cooperative Makoto.S1.Cooperative.Network

namespace WindowsPair
variable {bs xf yf prelude : Bytes} {xs ys : List Bytes} {p : Schema.Program}
    {depth budget slice n fid : Nat} {t : Packet} {ids : List Nat} {x y : Ofuda.Files.Ledger}

def release (bs xf : Bytes) (xs : List Bytes) (yf : Bytes) (ys : List Bytes)
    (prelude : Bytes) (depth budget slice n : Nat) :
    Option (Schema.Program × Packet × List Nat × Ofuda.Files.Ledger × Ofuda.Files.Ledger × Nat) := do
  let result ← goalScheduled bs xf xs yf ys depth budget slice n
  let (p,_,ids,x,y,fid) := result
  guard (Ofuda.Definitions.bound p prelude x y && Typed.Clock.Package.mainCheck p fid &&
    launches bs ids)
  return result

theorem releaseIff :
    release bs xf xs yf ys prelude depth budget slice n = some (p,t,ids,x,y,fid) ↔
    goalScheduled bs xf xs yf ys depth budget slice n = some (p,t,ids,x,y,fid) ∧
    Ofuda.Definitions.bound p prelude x y = true ∧ Typed.Clock.Package.mainCheck p fid = true ∧
    launches bs ids = true := by
  simp only [release,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Bool.and_eq_true]
  constructor
  · rintro ⟨_,run,_,⟨⟨labels,entry⟩,launch⟩,rfl⟩
    exact ⟨run,labels,entry,launch⟩
  rintro ⟨run,labels,entry,launch⟩
  exact ⟨_,run,(),⟨⟨labels,entry⟩,launch⟩,rfl⟩

theorem releaseSource
    (ok : release bs xf xs yf ys prelude depth budget slice n = some (p,t,ids,x,y,fid)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧
    Ofuda.Files.Bound bs xf xs x ∧ Ofuda.Files.Bound bs yf ys y ∧
    Ofuda.Definitions.Bound p prelude x y ∧
    Ofuda.Files.goals p t x = true ∧ Ofuda.Files.goals p t y = true ∧
    x.header.target = "x86_64-pc-windows-msvc" ∧ y.header.target = "aarch64-pc-windows-msvc" ∧
    p.entry = some fid ∧ ServiceRows.generate p = some t ∧ Generated.AllGoals p t := by
  obtain ⟨run,labels,_,launch⟩ := releaseIff.mp ok
  obtain ⟨checked,matched⟩ := readGoals run
  obtain ⟨same,_,_,a,b⟩ := Ofuda.Files.checkedGoals matched
  obtain ⟨left,right,pair,_⟩ := boundRuns checked
  obtain ⟨target,other,_⟩ := Ofuda.pairFacts pair
  obtain ⟨_,_,entry,made,goals,_⟩ := serviceBound checked launch
  exact ⟨same,left,right,Ofuda.Definitions.checked labels,a,b,target,other,entry,made,goals⟩

#print axioms releaseIff
#print axioms releaseSource
end WindowsPair
end Passage.Frontier.ListenerSteps.Balance
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
