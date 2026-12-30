import HostMixedShutdownSuspended

/-! Consume one real permit or cancellation. A completed worker notification targets the same suspended parent. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Listener.Configured (time)
variable {p : Schema.Program} {f : Func} {body : Raw.Block} {fd x : Int}
    {cap total level minimum slice : Nat} {worker caller b : Raw.Budget}
    {o : Heap.Oracle} {v w a : Mutex.Start} {m base : Mutex.Machine}
    {t s r : Mutex.Table} {out : PoolState emptyObs}

namespace Shutdown.Joint
open Mutex.Accept.Continuous
open Listener.Positive (codes)
variable {j u : Signal.Joint} {k : Signal.Choice} {now : Nat} {z : Spans}
    {yes : Bool} {value : Raw.Full.Value}

theorem delivered (h : Pending p (time level minimum slice v) f body z v fd cap total)
    (live : j.pool.tasks.read 1 = some (.live 10 v))
    (id : j.main.id = 1) (ready : j.main.wait = .ready) (empty : j.main.result = none)
    (sent : j.main.wake = some value) (code : value = codes.ok ∨ value = codes.cancelled)
    (worker : Raw.Budget) (m : Mutex.Machine) (now : Nat) (yes : Bool) :
    ∃ w, Retake p (time level minimum slice v) f body z v w fd cap total value ∧
      step p level minimum slice worker m j now (.select 1 yes) =
        some ⟨j.pool.resume 1 10 w,{j.main with wake := none}⟩ := by
  obtain ⟨w,next⟩ : ∃ w, Retake p (time level minimum slice v) f body z v w fd cap total value :=
    by rcases code with rfl|rfl; exact h.retry; exact h.cancel
  refine ⟨w,next,?_⟩
  rw [atPark live h.site]
  simp [sent,Signal.resume,live,Listener.Positive.wake,id,ready,empty,next.awake,guard]

theorem immediate (h : Pending p (time level minimum slice v) f body z v fd cap total)
    (live : j.pool.tasks.read 1 = some (.live 10 v))
    (id : j.main.id = 1) (active : Cooperative.Active j.main)
    (go : j.main.cancelled = true ∨ j.main.permit = true)
    (worker : Raw.Budget) (m : Mutex.Machine) (now : Nat) (yes : Bool) :
    let reply := if j.main.cancelled then codes.cancelled else codes.ok
    let result := if j.main.cancelled then j.main else {j.main with permit := false}
    ∃ w, Retake p (time level minimum slice v) f body z v w fd cap total reply ∧
      step p level minimum slice worker m j now (.select 1 yes) =
        some ⟨j.pool.resume 1 10 w,result⟩ := by
  cases cancelled : j.main.cancelled
  · have permit : j.main.permit = true := go.resolve_left (by simp [cancelled])
    obtain ⟨w,next⟩ := h.retry
    refine ⟨w,next,?_⟩
    rw [atPark live h.site]
    simp [active.2.1,Signal.sleep,live,Listener.Positive.sleep,id,active.1,active.2.2,
      h.switch,Cooperative.park,cancelled,permit,next.awake,guard]
  obtain ⟨w,next⟩ := h.cancel
  refine ⟨w,next,?_⟩
  rw [atPark live h.site]
  simp [active.2.1,Signal.sleep,live,Listener.Positive.sleep,id,active.1,active.2.2,
    h.switch,Cooperative.park,cancelled,next.awake,guard]

theorem notified {i : Nat}
    (h : Pending p (time level minimum slice v) f body z v fd cap total)
    (live : j.pool.tasks.read 1 = some (.live 10 v)) (wait : j.main.wait = .park none)
    (empty : j.main.result = none)
    (signal : Signal.notify p worker m j i = some u) (now : Nat) (yes : Bool) :
    ∃ w, Retake p (time level minimum slice v) f body z v w fd cap total codes.ok ∧
      step p level minimum slice worker m u now (.select 1 yes) =
        some ⟨u.pool.resume 1 10 w,{u.main with wake := none}⟩ := by
  have posted := Signal.signalled signal
  have kept : u.pool.tasks.read 1 = some (.live 10 v) := by
    rw [posted.after]
    simp [Signal.done,Tasks.Table.put,Ne.symm posted.worker,live]
  have wake : u.main = j.main.woken codes.ok := by
    simp [posted.wake,Cooperative.unpark,empty,wait]
  exact delivered h kept (by rw [wake];exact posted.target) (by rw [wake];rfl)
    (by rw [wake];exact empty) (by rw [wake];rfl) (Or.inl rfl) worker m now yes

#print axioms delivered
#print axioms immediate
#print axioms notified
end Shutdown.Joint
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
