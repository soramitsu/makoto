import HostTaskEchoFork

/-! Discharge the residual control obligation for Echo's actual
    descriptor-aware scheduler. This proof handles every route in
    the driver. Safety of each frame and service remains required. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
open Raw
open Mutex (Start Table)
open HostReserve.VC.Package.Echo.Parent (emptyObs)
variable {p : Schema.Program} {f : Func} {b big : Raw.Budget} {a : Advice}
    {s z : Raw.Config Window} {i n : Nat} {q u w : Start} {m : Driver emptyObs}
    {o : Heap.Oracle} {ops : List Nat} {j : Mutex.Accept.Post.Task}

open HostReserve.VC.Package.Echo.Parent (root)
open Mutex.Accept.Post (Trace before initialPart)

theorem convertedPath (path : Trace p b j ops s z) (nonempty : ops ≠ []) :
    Passage p b s z := by
  induction path with
  | done => contradiction
  | @step c t i xs _ _ go tail ih =>
    have first : Passage p b c (Raw.step Raw.machine p b (Mutex.Accept.Post.advice j i) c).state :=
      .one (by rw [go];rfl)
    cases xs with
    | nil => cases tail; exact first
    | cons _ _ => exact first.join (ih (by simp))

theorem convertReplies (up : Contains big root.budget)
    (ok : Relay.Entry.Socket.convert p q = some u) : Passage p big q.ctrl u.ctrl := by
  simp only [Relay.Entry.Socket.convert,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded] at ok
  obtain ⟨x,_,_,_,ok⟩ := ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  have replied : ∃ j, initialPart p j q = some u := by
    split at ok
    · exact ⟨none,ok⟩
    · exact ⟨some 2,ok⟩
    contradiction
  obtain ⟨j,ok⟩ := replied
  simp only [initialPart,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,_,ctrl,ran,frame,_,rfl⟩ := ok
  have nonempty : before j ≠ [] := by unfold before; split <;> simp
  exact (convertedPath (Mutex.Accept.Post.traced ran) nonempty).larger up

theorem socketReplies (parent : Contains big root.budget) (worker : Contains big b) :
    OnReplies p big m q (Relay.Entry.Socket.action p o b q) := by
  unfold Relay.Entry.Socket.action
  split
  · split
    · split
      next ok => exact firstCall parent ok
      trivial
    exact roundReplies worker
  split
  · trivial
  split
  · split
    next ok => exact convertReplies parent ok
    trivial
  unfold Mutex.Accept.dispatch
  split
  next ok => exact offerFork parent ok
  trivial

theorem socketFollows (parent : Contains big root.budget) (worker : Contains big b)
    (p : Schema.Program) (inv : Contract emptyObs) (o : Heap.Oracle) :
    Follows p big inv (Relay.Entry.Socket.system p o b) := by
  intro tag q apart checked src missing unwrapped oracle
  exact socketReplies parent worker

open HostReserve.VC (actual)
variable [Meaning] {input : HostReserve.VC.Input} {inv : Contract emptyObs}
    {tags : WorkerTags} {bs : List UInt8}

theorem socketFromBytes (parent : Contains input.budget root.budget)
    (worker : Contains input.budget b) (ok : checkStrata bs = some p)
    (checked : Goals p input f false inv (Relay.Entry.Socket.system p o b) tags) :
    (∀ y, Raw.Represents bs y ↔ y = p) ∧
    ∀ oracle, ∀ rs : Machine.Tape emptyObs,
      let req := actual input oracle rs
      let rate := allowance input.budget (tier p input.fid + 1)
      Complete p req f (Relay.Entry.Socket.system p o b) (fun _ => rate) (read bs req) :=
  (socketFollows parent worker p inv o).fromBytes ok checked

#print axioms convertedPath
#print axioms convertReplies
#print axioms socketReplies
#print axioms socketFollows
#print axioms socketFromBytes
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
