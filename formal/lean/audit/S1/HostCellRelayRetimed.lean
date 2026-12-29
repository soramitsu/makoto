import HostCellRelayReissue

/-! Bound both branches with the actual publication, including all
    intermediate worker selections on an independent service tape. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry.Suffix
open Schema Raw.Full Raw.Full.Goal Mutex.Accept
open Mutex (Start Table generic)
open Constructor Constructor.Entry
open Constructor.Entry.Transcript (agrees unused later)
open HostReserve.VC.Package.Echo.Parent (emptyObs inputsAt grant root)
open Nested.After.Minimum
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b : Raw.Budget}
    {q t : Start} {rs : Race.Tape} {xs : List Nat}
variable {s : Mutex.Chain} {header launch z child w : Start} {o : Heap.Oracle}
    {tape : Race.Tape}
variable {decl : Func} {deny accept : Post.Config} {body : EchoStart.Body} {sp : Span}
    {bs : List UInt8}

abbrev grantedPool (s : Mutex.Chain) (o : Heap.Oracle) (launch z child : Start) (rs : Race.Tape) :=
  resultPool (arrived s o launch rs) (later z rs) (later child rs) true

theorem bound [Meaning] (dec : Decision.inspect bs = some (p,s))
    (verified : Prefix.verified p = true) (h : Scheduled p o s header launch z child)
    (checked : Decision.Checked p s launch z child decl deny accept)
    (admitted : Admitted p (later z rs) (later child rs) w decl body sp)
    (tape : Race.Tape) :
    Race.Ends (Race.system p tape o) 6 (.running (arrived s o launch rs)) := by
  obtain ⟨_,accepted⟩ := checked.granted
  obtain ⟨yes,success⟩ := converted (tape := tape) h accepted rs
  obtain ⟨_,mu,counter,_⟩ := Mutex.contents s o (Mutex.joined h.approach.joined)
  let y := Choices.held (later z rs) true accept
  have solo : Choices.Solo (arrived s o launch rs) (later launch rs) := Choices.incomingOnly
  have pair := solo.fork rfl (later z rs) (later child rs)
  have before := pair.right w
  have after := (pair.left y).right w
  have all := rows h checked admitted tape
  by_cases pos : 0 < (WorkerTurn.first (Positive.withTape w tape)).status
  · obtain ⟨v,both⟩ := Race.positive dec verified admitted.call admitted.worker tape o pos
    refine Race.fork all (Race.relax ?_)
      (Race.relax (Race.late after success (both _ after.worker mu)))
    exact Race.early before yes success (both _ before.worker mu) (both _ (before.left y).worker mu)
  obtain ⟨v,go,_,_⟩ := quietStep checked admitted.call admitted.worker tape o (by omega)
  exact Race.fork all (Race.finishBefore before yes success counter go)
    (Race.finishAfter after success counter go)

theorem station [Meaning] (dec : Decision.inspect bs = some (p,s))
    (verified : Prefix.verified p = true) (h : Scheduled p o s header launch z child)
    (checked : Decision.Checked p s launch z child decl deny accept)
    (admitted : Admitted p (later z rs) (later child rs) w decl body sp)
    (tape : Race.Tape) (name : Nat → Nat) (different : name 1 ≠ name 2) :
    Station p (Race.system p tape o) name (grantedPool s o launch z child rs) := by
  obtain ⟨_,accepted⟩ := checked.granted
  obtain ⟨next,stop⟩ := converted (tape := tape) h accepted rs
  obtain ⟨_,mu,counter,_⟩ := Mutex.contents s o (Mutex.joined h.approach.joined)
  have solo : Choices.Solo (arrived s o launch rs) (later launch rs) := Choices.incomingOnly
  have pair := solo.fork rfl (later z rs) (later child rs)
  have job : Job p (Race.system p tape o) (later child rs) :=
    .next admitted.call.held.1 (admitted.action h.childCursor o tape)
      (either dec verified checked admitted.call admitted.worker tape o)
  have parent := ParentAt.convert pair.parent (Owners.replyRefs h name true)
    (Owners.pauseRefs name (later z rs) _ _) next stop
  refine ⟨(show 2 < 3 by decide),parent,.active pair.worker job mu counter,pair.vacant,?_⟩
  have aligned := (Owners.selectedOwners h name different true).2.2.2
  refine ⟨aligned.good,?_⟩
  intro id
  exact aligned.count id

#print axioms bound
#print axioms station
end Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry.Suffix
