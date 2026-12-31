import HostTypedProgram

/-! Obtain the source rule and its premises from the two published releases.
    In particular, neither the names used by the claims nor their interpretation
    are supplied independently of the source bytes. -/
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

open Raw.Full.Goal.WindowsMeaning
variable {r : Table}

def checkedRelease (bs xf : Bytes) (xs : List Bytes) (yf : Bytes) (ys : List Bytes)
    (prelude : Bytes) (depth budget slice n : Nat) :
    Option (Schema.Program × Packet × List Nat × Ofuda.Files.Ledger × Ofuda.Files.Ledger × Nat × Table) := do
  let (p,t,ids,x,y,fid) ← release bs xf xs yf ys prelude depth budget slice n
  let (_,_,r) ← WindowsMeaning.Bounded.check bs
  guard (frames p t ids && scopeCheck p t)
  return (p,t,ids,x,y,fid,r)

theorem checkedReleaseIff :
    checkedRelease bs xf xs yf ys prelude depth budget slice n = some (p,t,ids,x,y,fid,r) ↔
    release bs xf xs yf ys prelude depth budget slice n = some (p,t,ids,x,y,fid) ∧
    WindowsMeaning.Bounded.check bs = some (p,t,r) ∧
    frames p t ids = true ∧ scopeCheck p t = true := by
  simp only [checkedRelease,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq,Bool.and_eq_true]
  constructor
  · rintro ⟨_,_,_,_,_,_,run,_,_,_,meaning,_,checks,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    obtain ⟨rfl,rfl,_⟩ := releaseInterpreted run meaning
    exact ⟨run,meaning,checks⟩
  rintro ⟨run,meaning,checks⟩
  exact ⟨_,_,_,_,_,_,run,_,_,_,meaning,(),checks,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem checkedSource
    (ok : checkedRelease bs xf xs yf ys prelude depth budget slice n = some (p,t,ids,x,y,fid,r)) :
    program bs depth budget n = some (p,t,ids,fid,r) ∧ Generated.AllGoals p t ∧
    Independent p t ∧ WindowsMeaning.Bounded.Exact p r t ∧ FramesCorrect bs p ids fid := by
  obtain ⟨run,meaning,check,scope⟩ := checkedReleaseIff.mp ok
  obtain ⟨entry,all⟩ := releaseExecutable run
  have read := programIff.mpr ⟨framedIff.mpr ⟨entry,check⟩,meaning,scope⟩
  obtain ⟨_,_,_,_,indep,go⟩ := programSource read
  exact ⟨read,all,indep,go all⟩

#print axioms checkedReleaseIff
#print axioms checkedSource
end WindowsPair
end Passage.Frontier.ListenerSteps.Balance
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
