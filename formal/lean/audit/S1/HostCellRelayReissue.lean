import HostCellRelayOffer

/-! Re-run the closure admission on the published tape. The worker
    receives the actual suffix left after the parent accept. The
    service can still choose a distinct admitted worker tape. -/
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

open Worker.Joint.Single (cells)
open EchoParent

theorem delivered [Meaning] {out : Out}
    (h : Scheduled p o s header launch z child)
    (fn : Launch.inspect p = some (f,out))
    (admitted : Admitted p z child w decl body sp) (rs : Race.Tape) :
    ∃ v, Admitted p (later z rs) (later child rs) v decl body sp ∧ v.data.host.tape = rs := by
  have sent := (h.approach.links fn).2.2
  obtain ⟨c,v,made,entered,d⟩ := Child.handoff sent admitted.worker (later z rs)
    root.budget (by decide) (by decide)
  have eq := (spawn admitted.started rs).symm.trans made
  cases Option.some.inj eq
  have accepted : dispatch p f 4 (Launch.versions f) (Launch.input f) (cells.cloned 1 0)
      35 14 captures 7 (echo cells 1 0) root.budget (later z rs) = some (later child rs,v) := by
    rw [dispatch,sent.issued]
    exact echoExact admitted.worker (by decide) made entered d
  obtain ⟨_,_,issued,result⟩ := fromCheck accepted
  rw [sent.issued] at issued
  cases Option.some.inj issued
  exact ⟨v,⟨admitted.closure,admitted.worker,made,entered,d,⟨f,out,fn,accepted⟩,result⟩,d.stable.2.2.1⟩

abbrev arrived (s : Mutex.Chain) (o : Heap.Oracle) (launch : Start) (rs : Race.Tape) :=
  incoming s o (later launch rs)

theorem rows (h : Scheduled p o s header launch z child)
    (checked : Decision.Checked p s launch z child decl deny accept)
    (admitted : Admitted p (later z rs) (later child rs) w decl body sp) (tape : Race.Tape) :
    Choices.Exhaustive (Race.system p tape o) (arrived s o launch rs)
      (later z rs) (later child rs) w deny accept (Race.service p (Prefix.action p) tape) := by
  obtain ⟨_,refused⟩ := checked.refused
  obtain ⟨_,accepted⟩ := checked.granted
  obtain ⟨no,refusal⟩ := converted (tape := tape) h refused rs
  obtain ⟨yes,success⟩ := converted (tape := tape) h accepted rs
  have first := offer (tape := tape) h rs
  have worker := admitted.action h.childCursor o tape
  have service : (Race.system p tape o).dispatch w = Race.service p (Prefix.action p) tape w :=
    Choices.forward admitted.call
  have solo : Choices.Solo (arrived s o launch rs) (later launch rs) := Choices.incomingOnly
  have pair := solo.fork rfl (later z rs) (later child rs)
  have alone := solo.resume (Mutex.Accept.back (later z rs) none)
  exact ⟨solo.row first,alone.row no,(alone.resume _).row refusal,
    pair.row yes worker,(pair.left _).row success worker,(pair.right _).row yes service,
    ((pair.left _).right _).row success service⟩

#print axioms delivered
#print axioms rows
end Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry.Suffix
