import DataEquationGenerated

/-! Keep the checked bytes, identity and ordered statement at every
    observer position even when the source proof already closes that claim. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5500000

open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage (Drivers)
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi

open NativeProof EvidenceReplay
variable {bs observer base : Bytes} {profile : String} {rows : List Bytes}
    {d : Document} {p : Schema.Program} {t : Packet} {ls : List Line}
    {plan : Ranked.Plan} {depth i : Nat} {ids : List Nat} {q : Observed}

local notation "complete" => Generated.Recursive.Search.verify bs observer profile base rows plan depth =
  some (d,p,t,ls,ids)

theorem remaining (ok : complete) (bound : Nat) :
    Remainder p bound t ∧ ∀ drivers, Pending p ids drivers ↔
    Coverage.Transcript.Obligations p drivers ∧ Coverage.Transcript.Certified bs p drivers := by
  obtain ⟨_,accepted⟩ := Generated.Recursive.Search.exactReplay.mp ok
  obtain ⟨goals,_,routes⟩ := Generated.Recursive.evidence accepted
  exact ⟨exactRemainder.mpr goals,routes⟩

theorem recorded (ok : complete) (bound : Nat) (atIndex : d.goals[i]? = some q) :
    ∃ raw c digest g, rows[i]? = some raw ∧
      EvidenceRead.read raw = some c ∧ EvidenceWire.canonical c = some raw ∧
      EvidenceRead.digest (.str q.digest) = some digest ∧
      c.toExpected = ⟨profile,base,q.key.id,digest⟩ ∧
      (published t)[i]? = some g ∧ ls[i]? = some (q.key,g) ∧
      lookup ls q.key.id = [(q.key,g)] ∧ QuestionText.render p (q.key,g) = some q.text ∧
      ((g,i) ∈ pending p bound t ↔ settled p bound g = false) ∧
      ∀ m, Follows p m → @Claim.valid m p g := by
  have table := (Generated.Recursive.Search.checked ok).1
  obtain ⟨_,received⟩ := table.recorded
  obtain ⟨raw,c,digest,g,bytes,_,read,wire,goal,identity,pub,line,unique,text,_⟩ :=
    Receipts.fromRelease table.audited received atIndex
  refine ⟨raw,c,digest,g,bytes,read,wire,goal,identity,pub,line,unique,text,?_,?_⟩
  · rw [position,and_iff_right pub]
  intro m facts
  cases hit : settled p bound g with
  | true => exact justified facts hit
  | false => exact (remaining ok bound).1 m facts _ (position.mpr ⟨pub,hit⟩)

#print axioms remaining
#print axioms recorded
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive
