import HostCellRelayOrigin
import HostCellEntryPublication

/-! Read only the host answers actually requested on a successful
    ordinary path. Replaying those replies changes only the unused
    tape, including when the incoming tape has a different suffix. -/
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

abbrev asked (p : Schema.Program) (q : Start) :=
  Transcript.record q.data (Transcript.ask p q.data q.ctrl.live.stack)

def seen (b : Raw.Budget) (p : Schema.Program) (f : Func) :
    List Nat → Start → Transcript.Log
  | [],_ => []
  | _::rest,w =>
    match effectAt Raw.machine (generic grant) p f w.data w.ctrl.live.stack with
    | .error _ => []
    | .ok d => asked p w ++ seen b p f rest
        ⟨(Raw.step Raw.machine p b d.advice w.ctrl).state,d.data,w.aux⟩

variable {d : HostBox.Change emptyObs}

theorem change (plain : Mutex.independent p q.ctrl.live.stack = true)
    (did : effectAt Raw.machine (generic grant) p f q.data q.ctrl.live.stack = .ok d)
    (cursor : d.data.next = q.data.next) (stock : d.data.stock = q.data.stock)
    (same : agrees rs (asked p q)) :
    effectAt Raw.machine (generic grant) p f (later q rs).data (later q rs).ctrl.live.stack =
      .ok {d with data := Transcript.replace d.data (unused rs (asked p q)) d.data.next d.data.stock} := by
  have eq := Transcript.effect (f := f) plain same q.data.next q.data.stock grant grant
  change effectAt Raw.machine (generic grant) p f (later q rs).data q.ctrl.live.stack =
    Transcript.output (unused rs (asked p q)) q.data.next q.data.stock
      (effectAt Raw.machine (generic grant) p f q.data q.ctrl.live.stack) at eq
  rw [did] at eq
  rw [cursor,stock]
  exact eq

theorem originalStep (plain : Mutex.independent p q.ctrl.live.stack = true)
    (did : effectAt Raw.machine (generic grant) p f q.data q.ctrl.live.stack = .ok d)
    (cursor : d.data.next = q.data.next) (stock : d.data.stock = q.data.stock) :
    agrees q.data.host.tape (asked p q) ∧
    unused q.data.host.tape (asked p q) = d.data.host.tape := by
  have read : agrees q.data.host.tape (asked p q) := by
    unfold asked
    cases Transcript.ask p q.data q.ctrl.live.stack <;> simp [Transcript.record,agrees]
  have both := (change plain did cursor stock read).symm.trans did
  exact ⟨read,congrArg (fun v => v.data.host.tape) (Except.ok.inj both)⟩

theorem recorded (ran : runPathAt b p f xs q = some t) :
    agrees q.data.host.tape (seen b p f xs q) ∧
    unused q.data.host.tape (seen b p f xs q) = t.data.host.tape := by
  induction xs generalizing q with
  | nil => cases ran; exact ⟨by simp [seen,agrees],rfl⟩
  | cons i xs ih =>
    rw [runPathAt] at ran
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
      Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at ran
    obtain ⟨_,⟨⟨_,plain⟩,_⟩,ran⟩ := ran
    split at ran <;> try contradiction
    rename_i d did
    simp only [Option.bind_eq_some_iff,Calls.guarded] at ran
    obtain ⟨_,_,_,⟨⟨_,cursor⟩,stock⟩,next⟩ := ran
    obtain ⟨read,tail⟩ := originalStep plain did cursor stock
    obtain ⟨rest,left⟩ := ih next
    rw [seen,did]
    have yes := Transcript.joinLog read (ys := _) (by rw [tail]; exact rest)
    refine ⟨yes,?_⟩
    rw [(Transcript.pieces yes).2.2,tail]
    exact left

#print axioms change
#print axioms originalStep
#print axioms recorded
end Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry.Suffix
