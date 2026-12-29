import HostCellRelayScanBound

/-! Replaying exactly the replies consumed by a segment preserves
    the observed requests, instruction sequence and stopping state.
    Only the unread tape can differ. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry.Socket
open Schema Raw.Full Raw.Full.Goal Mutex.Accept
open Mutex (Start Table generic)
open Constructor.Entry.Transcript (agrees later unused)
open HostReserve.VC.Package.Echo.Parent (emptyObs grant root)
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

open Constructor.Entry
variable {p : Schema.Program} {s : Mutex.Chain} {f : Func} {q u v : Start}
    {xs : List Nat} {n : Nat} {o : Heap.Oracle} {rs : Race.Tape}


theorem consLog (go : proceed p f q = some u) (xs : List Nat) :
    Suffix.seen root.budget p f (site q :: xs) q =
      Suffix.asked p q ++ Suffix.seen root.budget p f xs u := by
  rw [proceed,runPath,runPathAt] at go
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded] at go
  obtain ⟨_,_,go⟩ := go
  split at go <;> try contradiction
  rename_i d did
  simp only [Option.bind_eq_some_iff,Calls.guarded,runPathAt,Option.some.injEq] at go
  obtain ⟨_,_,_,_,rfl⟩ := go
  rw [Suffix.seen,did]

theorem changedStep (go : proceed p f q = some u) (same : agrees rs (Suffix.asked p q)) :
    proceed p f (later q rs) = some (later u (unused rs (Suffix.asked p q))) := by
  have read := consLog go []
  rw [Suffix.seen,List.append_nil] at read
  have ok := Suffix.replay (b := root.budget) (xs := [site q]) go
    (rs := rs) (by rw [read]; exact same)
  rw [read] at ok
  exact ok

theorem sameAsked (same : agrees rs (Suffix.asked p q)) :
    Suffix.asked p (later q rs) = Suffix.asked p q := by
  have query : Transcript.ask p (later q rs).data (later q rs).ctrl.live.stack =
      Transcript.ask p q.data q.ctrl.live.stack := rfl
  unfold Suffix.asked at *
  rw [query]
  cases found : Transcript.ask p q.data q.ctrl.live.stack with
  | none => rfl
  | some a =>
    simp only [found,Transcript.record,agrees] at same
    change [(a,(rs 0 a).val)] = [(a,(q.data.host.tape 0 a).val)]
    rw [same.1]

theorem Segment.shift (steps : Segment p f q xs u)
    (same : agrees rs (Suffix.seen root.budget p f xs q)) :
    Segment p f (later q rs) xs (later u (unused rs (Suffix.seen root.budget p f xs q))) ∧
    Suffix.seen root.budget p f xs (later q rs) = Suffix.seen root.budget p f xs q := by
  induction steps generalizing rs with
  | here => exact ⟨.here,rfl⟩
  | @next q u v xs before go rest ih =>
    rw [consLog go] at same ⊢
    obtain ⟨head,tail,splitLog⟩ := Transcript.pieces same
    obtain ⟨path,eq⟩ := ih tail
    have next := changedStep go head
    rw [splitLog]
    refine ⟨.next before next path,?_⟩
    change Suffix.seen root.budget p f (site (later q rs) :: xs) (later q rs) = _
    rw [consLog next,sameAsked head,eq]

#print axioms consLog
#print axioms changedStep
#print axioms sameAsked
#print axioms Segment.shift
end Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry.Socket
