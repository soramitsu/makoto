import WindowsLaunchFinished

/-! A successful executable check returns the regenerated packet and
    its original entry. Every ordinary executable or test starts from
    the actual empty parameter list. Service correctness is separate. -/
namespace Makoto.S1.WindowsSource.Launch
open Schema Raw.Full Raw.Full.Goal
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Coverage.Transcript.Startup
open Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Passage.Frontier.ListenerSteps.Balance
open WindowsPair WindowsMeaning Carriers Carriers.Live
open NativeProof EvidenceReplay
open Erased.Interleaved.Table.Compound.Recursive
open HostReserve.Projected
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable {bs : List UInt8} {p : Schema.Program} {t : Packet} {ids : List Nat} {fid : Nat}
    {r : WindowsMeaning.Table}

open Generated CoreVC.Native
variable {xf yf prelude : Bytes} {xs ys : List Bytes} {x y : Ofuda.Files.Ledger}

open Execution
open HostReserve.Projected.OrdinaryBodies
open HostReserve.VC (actual)
open HostReserve.VC.Bound (threshold)
variable {i : Nat} {f : Func} {m : Meaning}

open ValidatorBridge.Flow.Joins.Standalone (scan Audit)
variable {a : Audit}

def check (bs : Bytes) := do
  let (p,t,ids,fid,r) ← verify bs
  let a ← scan bs 256 64 ids fid
  guard (ready p ids fid)
  return (p,t,ids,fid,r,a)

theorem checked : check bs = some (p,t,ids,fid,r,a) ↔
    verify bs = some (p,t,ids,fid,r) ∧ scan bs 256 64 ids fid = some a ∧ ready p ids fid = true := by
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨_,_,_,_,_,read,_,run,_,ok,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨read,run,ok⟩
  rintro ⟨read,run,ok⟩
  exact ⟨_,_,_,_,_,read,_,run,(),ok,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem launched (ok : check bs = some (p,t,ids,fid,r,a)) :
    validate bs = some (p,t,ids,fid,r,a) ∧ Generated.AllGoals p t ∧
    FullResult bs p t ids fid r ∧ Begins bs p ids fid r ∧ Finished bs p ids fid := by
  obtain ⟨verifiedCore,accept,can⟩ := checked.mp ok
  obtain ⟨entry,_,all⟩ := byteCheck verifiedCore accept
  obtain ⟨read,goals⟩ := discharges verifiedCore
  exact ⟨entry,(sameGoals (translation.mp read).1).mpr goals,all,(tested all can).2⟩

theorem alsoPaired (ok : check bs = some (p,t,ids,fid,r,a))
    {q : Schema.Program} {u : Packet} {js : List Nat} {j : Nat} {s : WindowsMeaning.Table}
    (proof : WindowsSource.qualify bs xf xs yf ys prelude = some (q,u,js,x,y,j,s)) :
    q = p ∧ u = t ∧ js = ids ∧ j = fid ∧ s = r ∧ Finished bs q js j := by
  have left := (pairedCorrect proof).2.2.2.2.1
  have right := (validated.mp (launched ok).1).1
  have agree := Option.some.inj (left.symm.trans right)
  simp only [Prod.mk.injEq] at agree
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := agree
  exact ⟨rfl,rfl,rfl,rfl,rfl,(launched ok).2.2.2.2⟩

#print axioms checked
#print axioms launched
#print axioms alsoPaired
end Makoto.S1.WindowsSource.Launch
