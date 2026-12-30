import HostGrantedSource

/-! Connect the lifetime check to actual ordered receipts and the
    two-architecture certificate. No manually stated body judgments
    or assumed package proofs are inputs. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant
open Schema Raw.Full Raw.Full.Goal Raw.Full.SharedHeap.Schedule.Lifetime
open Tasks.Selection.Terminal.Search
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 8192
open Coverage.Transcript (Certified)
open Coverage.Transcript.Startup Coverage.Transcript.ServiceRows
open Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint.Passage.Frontier
open ListenerSteps.Balance
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Offset
variable {bs base : List UInt8} {profile : String} {rows : List (List UInt8)}
    {p : Schema.Program} {packet : Packet} {s : Mutex.Chain}
    {depth budget minimum slice n extra : Nat} {pick : Profiles.Policy}

open NativeProof EvidenceReplay Ukehi Generated

def release (bs : List UInt8) (profile : String) (base : List UInt8) (rows : List (List UInt8))
    (depth budget : Nat) (pick : Profiles.Policy) (minimum slice n extra : Nat) := do
  let (p,t,ids) ← Generated.Automatic.replay bs profile base rows depth budget
  guard (ids == [10] && WindowsPair.passes bs slice ids && WindowsPair.covers bs p ids)
  let (_,s) ← inspect bs pick minimum slice n extra
  return (p,t,s)

theorem opened (ok : release bs profile base rows depth budget pick minimum slice n extra =
    some (p,packet,s)) :
    WindowsPair.inspect bs depth budget slice = some (p,packet,[10]) ∧
    Generated.AllGoals p packet ∧ inspect bs pick minimum slice n extra = some (p,s) := by
  simp only [release,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq,Static.guarded,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨_,_,_,ran,_,⟨⟨rfl,pass⟩,extra⟩,other,_,checked,rfl,rfl,rfl⟩ := ok
  have original := (Generated.Automatic.rechecked.mp ran).1
  obtain ⟨same,_,_,goals,_⟩ := Generated.Automatic.independent ran
  have read := (Entry.exercised (inspected.mp checked).1).1
  have eq := (same other).mp ((read other).mpr rfl)
  exact ⟨WindowsPair.inspected.mpr ⟨original,pass,extra⟩,goals,eq ▸ checked⟩

theorem certified (ok : release bs profile base rows depth budget pick minimum slice n extra =
    some (p,packet,s)) :
    (∀ z, Raw.Represents bs z ↔ z = p) ∧
      Coverage.Transcript.ServiceRows.generate p = some packet ∧
      (∃ m, Raw.Full.Goal.Follows p m) ∧ Generated.AllGoals p packet ∧
      Coverage.Transcript.Certified bs p (drivers p pick minimum slice) ∧
      Observed bs p (drivers p pick minimum slice) s n extra := by
  obtain ⟨read,claims,checked⟩ := opened ok
  obtain ⟨same,gen,model,all⟩ := source read claims checked
  exact ⟨same,gen,model,claims,all⟩

theorem paired {xf yf : Bytes} {xs ys : List Bytes} {left right : Ofuda.Header}
    (ok : WindowsPair.qualify bs xf xs yf ys depth budget slice =
      some (p,packet,[10],left,right))
    (checked : inspect bs pick minimum slice n extra = some (p,s)) :
    Coverage.Transcript.Certified bs p (drivers p pick minimum slice) ∧
      Observed bs p (drivers p pick minimum slice) s n extra := by
  obtain ⟨read,goals⟩ := WindowsPair.fromPair ok
  exact (source read goals checked).2.2.2

#print axioms opened
#print axioms certified
#print axioms paired
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant
