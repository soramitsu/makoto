import HostTypedSingleReplay

/-! A single archive proves the source implication's premise by
    replay of its own ordered rows. Recover the statement hashes,
    input identities and execution results from one success. -/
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

namespace Single
open CoreVC.Native
variable {file : Bytes} {rows : List Bytes} {h : Ofuda.Files.Ledger}

variable {target : Target}

def check (target : Target) (bs prelude file : Bytes) (rows : List Bytes) (depth budget n : Nat) :
    Option (Schema.Program × Packet × List Nat × Nat × Table × Ofuda.Files.Ledger) := do
  let (p,t,ids,i,r) ← program bs depth budget n
  guard (Evaluations.calls p r ids)
  let h ← replay target bs prelude file rows p t
  return (p,t,ids,i,r,h)

theorem checked :
    check target bs prelude file rows depth budget n = some (p,t,ids,fid,r,h) ↔
    program bs depth budget n = some (p,t,ids,fid,r) ∧ Evaluations.calls p r ids = true ∧
    replay target bs prelude file rows p t = some h := by
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨_,_,_,_,_,read,_,valid,_,proof,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨read,valid,proof⟩
  rintro ⟨read,valid,proof⟩
  exact ⟨_,_,_,_,_,read,(),valid,_,proof,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem verified
    (ok : check target bs prelude file rows depth budget n = some (p,t,ids,fid,r,h)) :
    Ofuda.Files.Bound bs file rows h ∧ h.header.target = triple target ∧
    Printed p prelude h ∧ Ofuda.Files.goals p t h = true ∧
    ∃ ls, Ofuda.verify bs file rows depth budget = some (p,t,ids,h.header,ls) := by
  obtain ⟨read,_,proof⟩ := checked.mp ok
  exact (replayIff read).mp proof

theorem source (ok : check target bs prelude file rows depth budget n = some (p,t,ids,fid,r,h)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ p.entry = some fid ∧
    ServiceRows.generate p = some t ∧ (∃ m, Goal.Follows p m) ∧
    rows.length = (Discharged.published t).length ∧ Generated.AllGoals p t ∧
    Control p fid ∧ ReturnedLengths p ∧ Evaluations.Domain p r ∧
    Enforced bs p t ids fid r ∧ Returns p r ∧ Evaluations.Truth p r := by
  obtain ⟨read,checks,_⟩ := checked.mp ok
  obtain ⟨_,_,_,_,_,run⟩ := verified ok
  obtain ⟨_,_,_,_,_,_,size,count,_,goals,_⟩ := Ofuda.source run
  obtain ⟨same,entry,made,model,control,lengths,domain,proved⟩ := Evaluations.source read checks
  exact ⟨same,entry,made,model,size.trans count,goals,control,lengths,domain,proved goals⟩

#print axioms checked
#print axioms verified
#print axioms source
end Single
end WindowsPair
end Passage.Frontier.ListenerSteps.Balance
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
