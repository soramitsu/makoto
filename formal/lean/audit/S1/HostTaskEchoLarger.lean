import HostTaskEchoResume

/-! Lift the continuation and its possible worker to one common
    task budget. The new scheduler preserves the raw path theorem. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
open Mutex (Start generic)
open Mutex.Accept
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
variable {p : Schema.Program} {f : Func} {b big : Raw.Budget}
    {q u w : Start} {m : Driver emptyObs} {o : Heap.Oracle}
    {j : Post.Task} {stop final : Post.Config} {ops : List Nat}

namespace Again

variable {x : Mutex.Act} {s : Post.Config} {worker : Raw.Budget}
    {k : Option Tasks.TaskId → Start}

theorem liftFork (up : Contains big b) (h : Fork p b q u k s) : Fork p big q u k s :=
  ⟨h.prior.imp_right (fun path => path.larger up),h.site,fun i => (h.parent i).larger up⟩

theorem liftPath (up : Contains big b) (path : OnReplies p b m q x) :
    OnReplies p big m q x := by
  cases x <;> simp only [OnReplies,Tracked] at path ⊢
  · exact path.larger up
  · exact fun v admitted => (path v admitted).larger up
  · obtain ⟨z,made⟩ := path
    exact ⟨z,liftFork up made⟩
  case withLock => exact fun v cell o new reply body => (path v cell o new reply body).larger up
  all_goals exact fun v => (path v).larger up

theorem replies (base : Contains big root.budget) (service : Contains big worker)
    (parent : Contains big b) :
    OnReplies p big m q ((system p o b worker).dispatch q) := by
  by_cases cut : Relay.Entry.Socket.action p o worker q = .fault .limit
  · cases go : attempt p b q with
    | none => rw [retained go];exact socketReplies base service
    | some act =>
      rw [exactStep go cut]
      exact liftPath parent (progress go)
  rw [same cut]
  exact socketReplies base service

theorem follows (base : Contains big root.budget) (service : Contains big worker)
    (parent : Contains big b) (p : Schema.Program) (inv : Contract emptyObs) (o : Heap.Oracle) :
    Follows p big inv (system p o b worker) := by
  intro tag q apart frame src first wrapper oracle
  exact replies base service parent

open HostReserve.VC (actual)
variable [Meaning] {input : HostReserve.VC.Input} {inv : Contract emptyObs}
    {tags : WorkerTags} {bs : List UInt8}

theorem fromBytes (base : Contains input.budget root.budget)
    (service : Contains input.budget worker) (parent : Contains input.budget b)
    (ok : checkStrata bs = some p) (checked : Goals p input f false inv (system p o b worker) tags) :
    (∀ y, Raw.Represents bs y ↔ y = p) ∧
    ∀ oracle, ∀ rs : Machine.Tape emptyObs,
      let req := actual input oracle rs
      let rate := allowance input.budget (tier p input.fid + 1)
      Complete p req f (system p o b worker) (fun _ => rate) (read bs req) :=
  (follows base service parent p inv o).fromBytes ok checked

#print axioms liftFork
#print axioms liftPath
#print axioms replies
#print axioms follows
#print axioms fromBytes
end Again
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
