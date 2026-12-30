import HostMixedFirstRejected

/-! Both resumed states come from the actual fork. The refusal
    closes the socket and increments the failure counter before
    re-entering the loop. A grant leaves both tasks runnable. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Alone
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

namespace FirstPair
variable {obs : Machine.Obs} {m : Driver obs} {r : Pool obs}
    {v q c : Node obs} {j : Nat}

open Mutex.Accept
open Listener.Configured (time send frame)
open Listener.Configured.Reply
variable {p : Schema.Program} {caller worker : Raw.Budget} {q₀ u child : Mutex.Start}
    {level minimum slice : Nat} {base : Mutex.Machine} {o : Heap.Oracle}
    {s : Mutex.Table}

open Listener.Configured.Reply.Refusal
variable {x y : Int} {f : Schema.Func}

def admitted (s : Mutex.Table) (u child yes : Mutex.Start) :=
  (Tasks.Selection.fork s 1 10 14 child (Mutex.Accept.back u) true).resume 1 10 yes

theorem runnable (one : Only s q₀) (bound : 1 < s.tasks.next) (u child yes : Mutex.Start) :
    Live (admitted s u child yes) s.tasks.next yes child := by
  have bothJobs := issued one (Nat.ne_of_gt bound) child (Mutex.Accept.back u)
  refine ⟨rfl,?_,?_⟩
  · unfold admitted
    simp only [Tasks.Pool.resume,Tasks.Table.put,if_neg (Nat.ne_of_gt bound)]
    exact bothJobs.worker
  intro i h k
  unfold admitted
  simp only [Tasks.Pool.resume,Tasks.Table.put,if_neg h]
  exact bothJobs.only i h k

theorem headers (hit : send p ⟨q₀.ctrl.ticks+5,level⟩ worker q₀ = some (u,child))
    (ok : Listener.Configured.Reply.checked p = true)
    (read : source q₀ = true) (free : EchoDetach.Free (frame q₀)) (wide : 4 ≤ slice)
    (input : Refusal.inspect p q₀ = some (f,x)) (dest : Refusal.slots f = true)
    (one : Only s q₀) (bound : 1 < s.tasks.next)
    (cell : s.cells.read 2 = some ⟨.atomic,3,EchoCounter.word y⟩)
    (valid : Raw.Data.inRange .U64 y = true)
    (add : (machineAt p level minimum slice worker base caller o).wrap 3 = AtomicWords.add)
    (fallback : Mutex.Machine) :
    let m := machineAt p level minimum slice worker base caller o
    let returned := fun j => Resumed p (time level minimum slice (Mutex.Accept.back u j)) u j
    ∃ no yes d t v, returned none no ∧ returned (some s.tasks.next) yes ∧
      Requested p (time level minimum slice no) no x d ∧
      Rejoined p (time level minimum slice (d.resume 42 (EchoCounter.word y))) d y v ∧
      t = (raised (declined s u child no) d y).resume 1 10 v ∧
      Restored s t q₀ v y ∧ Listener.header yes = true ∧
      Live (admitted s u child yes) s.tasks.next yes child ∧
      (Reader.Limit.Decision.FirstWrap.Counter.Capacity.Response.offered p level worker
        fallback m s q₀ ↔ Safe m (.running t) ∧ Safe m (.running (admitted s u child yes))) := by
  intro m returned
  obtain ⟨no,yes,paid,grant,eq⟩ := immediate (base := base) (caller := caller) (o := o)
    (minimum := minimum) hit ok read free wide fallback s bound
  obtain ⟨t,v,d,request,rejoin,table,kept,last⟩ :=
    rejected hit ok read free wide input dest one cell valid add paid
  exact ⟨no,yes,d,t,v,paid,grant,request,rejoin,table,kept,grant.granted.1,
    runnable one bound u child yes,eq.trans (and_congr last Iff.rfl)⟩

#print axioms runnable
#print axioms headers
end FirstPair
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Alone
