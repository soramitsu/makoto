import WindowsSourceExecution

/-! Only the original bytes go into the additional store and entry
    checks. Reuse the decoded entry and task set on both receipt paths.
    Neither an omitted function nor its arguments can be selected by a
    validator report. -/
namespace Makoto.S1.WindowsSource.Execution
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

open ValidatorBridge.Flow.Joins.Standalone
open ValidatorBridge.Flow.Joins
open HostReserve.Projected.OrdinaryBodies
variable {a : Audit}

def validate (bs : Bytes) := do
  let (p,t,ids,fid,r) ← translate bs
  let a ← scan bs 256 64 ids fid
  return (p,t,ids,fid,r,a)

theorem validated :
    validate bs = some (p,t,ids,fid,r,a) ↔
    translate bs = some (p,t,ids,fid,r) ∧ scan bs 256 64 ids fid = some a := by
  simp only [validate,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨_,_,_,_,_,read,_,ok,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨read,ok⟩
  rintro ⟨read,ok⟩
  exact ⟨_,_,_,_,_,read,_,ok,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem soundness (read : validate bs = some (p,t,ids,fid,r,a)) :
    Generated.AllGoals p t → FullResult bs p t ids fid r :=
  full (validated.mp read).1 (validated.mp read).2

theorem byteCheck (proof : verify bs = some (p,t,ids,fid,r))
    (pass : scan bs 256 64 ids fid = some a) :
    validate bs = some (p,t,ids,fid,r,a) ∧
    ValidatorBridge.Flow.Joins.Standalone.check bs 256 64 = some (a,fid) ∧
    FullResult bs p t ids fid r := by
  obtain ⟨source,claims⟩ := discharges proof
  have accepted := validated.mpr ⟨source,pass⟩
  exact ⟨accepted,(fromVerified proof).mpr pass,
    soundness accepted ((sameGoals (translation.mp source).1).mpr claims)⟩

theorem fileCheck {target : Single.Target}
    (proof : accepts target bs prelude xf xs = some (p,t,ids,fid,r,x))
    (pass : scan bs 256 64 ids fid = some a) :
    validate bs = some (p,t,ids,fid,r,a) ∧ FullResult bs p t ids fid r := by
  obtain ⟨read,_,_,_,claims,_⟩ := archive proof
  exact ⟨validated.mpr ⟨read,pass⟩,full read pass claims⟩

theorem both (proof : WindowsSource.qualify bs xf xs yf ys prelude = some (p,t,ids,x,y,fid,r))
    (pass : scan bs 256 64 ids fid = some a) :
    validate bs = some (p,t,ids,fid,r,a) ∧
    FullResult bs p t ids fid r ∧
    ∀ i, (i < xs.length ∨ i < ys.length) ↔
      ∃ g, (published t)[i]? = some g ∧ WindowsSource.Joint p x y xs ys i g := by
  obtain ⟨read,exec⟩ := fileCheck (eachTarget proof).2 pass
  exact ⟨read,exec,atWitness proof⟩

#print axioms validated
#print axioms soundness
#print axioms byteCheck
#print axioms fileCheck
#print axioms both
end Makoto.S1.WindowsSource.Execution
