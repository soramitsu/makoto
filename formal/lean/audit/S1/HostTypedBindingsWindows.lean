import HostScheduleWindows
import HostTypedBindingsPair

/-! The new file checks and the existing source and scheduler checks
    use exactly the same input bytes. Both projections recover the
    same canonical headers by decoding those files. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 5700000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Mutex.Accept.Continuous
namespace Passage.Frontier.ListenerSteps.Balance
open Offset ServiceRows ServiceRows.Discharged.Binding QuestionText
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Generated
open NativeProof EvidenceReplay Ukehi CoreVC.Native
open Makoto.S1.Cooperative Makoto.S1.Cooperative.Network

namespace WindowsPair
variable {bs xf yf : Bytes} {xs ys : List Bytes} {p : Schema.Program}
    {depth budget slice n fid : Nat} {t : Packet} {ids : List Nat} {x y : Ofuda.Files.Ledger}

def boundScheduled (bs xf : Bytes) (xs : List Bytes) (yf : Bytes) (ys : List Bytes)
    (depth budget slice n : Nat) :
    Option (Schema.Program × Packet × List Nat × Ofuda.Files.Ledger × Ofuda.Files.Ledger × Nat) := do
  let (x,y) ← Ofuda.Files.check bs xf xs yf ys
  let (p,t,ids,_,_,fid) ← scheduled bs xf xs yf ys depth budget slice n
  return (p,t,ids,x,y,fid)

theorem readBound (ok : boundScheduled bs xf xs yf ys depth budget slice n =
    some (p,t,ids,x,y,fid)) :
    scheduled bs xf xs yf ys depth budget slice n = some (p,t,ids,x.header,y.header,fid) ∧
    Ofuda.Files.check bs xf xs yf ys = some (x,y) := by
  simp only [boundScheduled,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,_,files,_,_,_,_,_,_,core,rfl,rfl,rfl,rfl,rfl,rfl⟩ := ok
  obtain ⟨a,b,_⟩ := Ofuda.Files.checked files
  have qual := (readScheduled core).1
  simp only [qualify,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at qual
  obtain ⟨_,_,_,_,_,reader,_,_,rfl,rfl,rfl,rfl,rfl⟩ := qual
  obtain ⟨_,left,right,_⟩ := runs reader
  rw [Option.some.inj ((Ofuda.verified.mp left).1.symm.trans a.original),
    Option.some.inj ((Ofuda.verified.mp right).1.symm.trans b.original)] at core
  exact ⟨core,files⟩

theorem bindScheduled (core : scheduled bs xf xs yf ys depth budget slice n =
    some (p,t,ids,x.header,y.header,fid))
    (files : Ofuda.Files.check bs xf xs yf ys = some (x,y)) :
    boundScheduled bs xf xs yf ys depth budget slice n = some (p,t,ids,x,y,fid) := by
  simp [boundScheduled,core,files]

#print axioms readBound
#print axioms bindScheduled
end WindowsPair
end Passage.Frontier.ListenerSteps.Balance
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
