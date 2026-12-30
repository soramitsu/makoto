import HostTaskEchoAdmit

/-! Exhaust both scheduler replies at the second offer, regardless
    of which older worker ran in between. A successful issue uses
    the current fresh identifier. No saved task is overwritten. -/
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

open Worker.Joint.Single (cells)

namespace Again
variable {x : Int} {c t : Start} {worker : Raw.Budget} {r : Mutex.Table}

variable {g : Func} {body : EchoStart.Body} {sp : Span} {decl : Out}

theorem bothReplies (ok : refork p o b q = some (u,c)) (free : Separate q) :
    let m := extended p o b worker
    ∀ out, Tasks.Fire m r 1 10 (m.dispatch q) out ↔
      ∃ yes, out = .running (resultPool r u c yes) := by
  intro m out
  have action : m.dispatch q = .spawn 14 c (Mutex.Accept.back u) :=
    dispatchAgain ok free
  rw [action]
  constructor
  · intro fire
    cases fire
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩
  rintro ⟨yes,rfl⟩
  cases yes
  · exact .spawnNo
  · exact .spawnYes

theorem issued (ok : refork p o b q = some (u,c)) (free : Separate q)
    (live : r.tasks.read 1 = some (.live 10 q)) (fresh : 1 < r.tasks.next) (yes : Bool) :
    let t := resultPool r u c yes
    Tasks.Step (extended p o b worker) (.running r) (.running t) ∧
    t.cells = r.cells ∧
    t.tasks.read 1 = some (.live 10
      (Mutex.Accept.back u (if yes then some r.tasks.next else none))) ∧
    t.tasks.next = (if yes then r.tasks.next+1 else r.tasks.next) ∧
    t.tasks.read r.tasks.next = (if yes then some (.live 14 c) else r.tasks.read r.tasks.next) ∧
    ∀ i, i ≠ 1 → i < r.tasks.next → t.tasks.read i = r.tasks.read i := by
  intro t
  refine ⟨.schedule live ((bothReplies ok free _).mpr ⟨yes,rfl⟩),?_⟩
  have a := Nat.ne_of_lt fresh
  cases yes <;> simp [t,resultPool,Tasks.Rights.fork,Tasks.Pool.resume,Tasks.Table.put,
    Tasks.Table.push,a,a.symm]
  all_goals intro i ne hi
  all_goals simp [ne,Nat.ne_of_lt hi]

theorem issuedWorker [Meaning] (ok : refork p o b q = some (u,c)) (free : Separate q)
    (live : r.tasks.read 1 = some (.live 10 q)) (fresh : 1 < r.tasks.next)
    (checked : EchoParent.Launch.inspect p = some (f,decl))
    (point : EchoStart.Worker p g body sp) :
    let t := resultPool r u c true
    let m := extended p o b worker
    ∃ x w, Relay.Entry.Socket.descriptor q = some x ∧
      Child.Dispatch p g body u root.budget cells x 0 c w ∧ w.data.host.tape = q.data.host.tape ∧
      Tasks.Step m (.running r) (.running t) ∧
      Tasks.Step m (.running t) (.running (t.resume r.tasks.next 14 w)) ∧
      (∀ i, i ≠ 1 → i < r.tasks.next →
        (t.resume r.tasks.next 14 w).tasks.read i = r.tasks.read i) := by
  intro t m
  obtain ⟨x,w,read,d,entered,tape⟩ := (offered ok).admitted checked point
  obtain ⟨first,_,_,_,atChild,rest⟩ := issued (worker := worker) ok free live fresh true
  have step : Relay.Entry.Socket.action p o worker c = .next w :=
    Relay.Entry.Socket.call d entered o worker
  have call : (system p o b worker).dispatch c = .next w := by
    rw [same (by simp [step]),step]
  refine ⟨x,w,read,d,tape,first,.schedule atChild ?_,?_⟩
  · have act : m.dispatch c = .next w :=
      (handled (by simp [call])).trans call
    rw [act]
    exact .next
  intro i ne lt
  simp only [Tasks.Pool.resume,Tasks.Table.put,if_neg (Nat.ne_of_lt lt)]
  exact rest i ne lt

open HostReserve.VC (actual)
variable [Meaning] {input : HostReserve.VC.Input} {inv : Contract emptyObs}
    {tags : WorkerTags} {bs : List UInt8}

theorem extendedBytes (base : Contains input.budget root.budget)
    (service : Contains input.budget worker) (parent : Contains input.budget b)
    (ok : checkStrata bs = some p) (checked : Goals p input f false inv (extended p o b worker) tags) :
    (∀ y, Raw.Represents bs y ↔ y = p) ∧
    ∀ oracle, ∀ rs : Machine.Tape emptyObs,
      let req := actual input oracle rs
      let rate := allowance input.budget (tier p input.fid + 1)
      Complete p req f (extended p o b worker) (fun _ => rate) (read bs req) :=
  (extendFollows base service parent p inv o).fromBytes ok checked

#print axioms bothReplies
#print axioms issued
#print axioms issuedWorker
#print axioms extendedBytes
end Again
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
