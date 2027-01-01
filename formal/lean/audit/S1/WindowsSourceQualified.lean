import WindowsSourceArchive

/-! The paired reader is a single check of both release inputs. It
    entails the two one-target results with identical decoded Core,
    public declarations, service entries and recursive model. -/
namespace Makoto.S1.WindowsSource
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

def qualify (bs xf : Bytes) (xs : List Bytes) (yf : Bytes) (ys : List Bytes) (prelude : Bytes) := do
  let out ← checkedRelease bs xf xs yf ys prelude 2 108 19 64
  let (p,t,ids,_,_,fid,r) := out
  guard (Evaluations.calls p r ids && (Specifications.Demands.Typed.Roots.check bs ids).isSome &&
    Supported p t ids fid)
  return out

local notation "passed" => qualify bs xf xs yf ys prelude = some (p,t,ids,x,y,fid,r)

theorem qualified : passed ↔
    checkedRelease bs xf xs yf ys prelude 2 108 19 64 = some (p,t,ids,x,y,fid,r) ∧
    Evaluations.calls p r ids = true ∧
    (Specifications.Demands.Typed.Roots.check bs ids).isSome = true ∧
    Supported p t ids fid = true := by
  simp only [qualify,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq,Bool.and_eq_true]
  constructor
  · rintro ⟨_,_,_,_,_,_,_,read,_,⟨⟨calls,roots⟩,scope⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨read,calls,roots,scope⟩
  rintro ⟨read,calls,roots,scope⟩
  exact ⟨_,_,_,_,_,_,_,read,(),⟨⟨calls,roots⟩,scope⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem eachTarget (ok : passed) :
    accepts .x64 bs prelude xf xs = some (p,t,ids,fid,r,x) ∧
    accepts .arm64 bs prelude yf ys = some (p,t,ids,fid,r,y) := by
  obtain ⟨read,calls,roots,scope⟩ := qualified.mp ok
  obtain ⟨left,right⟩ := Single.separate read calls
  exact ⟨acceptsIff.mpr ⟨left,roots,scope⟩,acceptsIff.mpr ⟨right,roots,scope⟩⟩

theorem distinctSources (ok : passed) : xf ≠ yf := by
  intro eq
  subst yf
  obtain ⟨a,b⟩ := eachTarget ok
  exact Single.different (acceptsIff.mp a).1 (acceptsIff.mp b).1

theorem pairedCorrect (ok : passed) :
    Ofuda.Files.Bound bs xf xs x ∧ Ofuda.Files.Bound bs yf ys y ∧
    xs.length = (published t).length ∧ ys.length = (published t).length ∧
    translate bs = some (p,t,ids,fid,r) ∧ Generated.AllGoals p t ∧ AllGoals p t ∧
    Correct bs p := by
  obtain ⟨left,right⟩ := eachTarget ok
  obtain ⟨raw,a,_,n,claims,goals,result⟩ := archive left
  obtain ⟨_,b,_,k,_⟩ := archive right
  exact ⟨a,b,n,k,raw,claims,goals,result⟩

#print axioms qualified
#print axioms eachTarget
#print axioms distinctSources
#print axioms pairedCorrect
end Makoto.S1.WindowsSource
