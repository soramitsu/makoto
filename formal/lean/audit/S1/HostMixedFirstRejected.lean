import HostMixedFirstIncrement
import HostTaskReplyComplete

/-! A failed first spawn has a single atomic outcome. Recover
    the next runnable listener, the wrapped value and the actual
    host effects. Keeping the full pool makes another cycle possible. -/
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
variable {x y : Int} {d : Again.Increment} {f : Schema.Func}
    {a : Mutex.Start} {run : Mutex.Machine}

def declined (s : Mutex.Table) (u child v : Mutex.Start) :=
  (Tasks.Selection.fork s 1 10 14 child (Mutex.Accept.back u) false).resume 1 10 v

structure Restored (s t : Mutex.Table) (q v : Mutex.Start) (y : Int) : Prop where
  alone : Only t v
  fresh : t.tasks.next = s.tasks.next
  lock : t.cells.read 1 = s.cells.read 1
  count : t.cells.read 2 = some ⟨.atomic,3,EchoCounter.word (EchoCounter.update .failed y)⟩
  clock : v.ctrl.ticks = q.ctrl.ticks+13
  history : v.data.host.world.history.length = q.data.host.world.history.length+1
  tail : v.data.host.tape = Machine.tail q.data.host.tape
  next : v.data.next = q.data.next
  stock : v.data.stock = q.data.stock
  slots : v.aux = setSlot q.aux 38 (some (.record 3 []))

theorem rejected (hit : send p ⟨q₀.ctrl.ticks+5,level⟩ worker q₀ = some (u,child))
    (ok : Listener.Configured.Reply.checked p = true)
    (read : source q₀ = true) (free : EchoDetach.Free (frame q₀)) (wide : 4 ≤ slice)
    (input : Refusal.inspect p q₀ = some (f,x)) (dest : Refusal.slots f = true)
    (one : Only s q₀) (cell : s.cells.read 2 = some ⟨.atomic,3,EchoCounter.word y⟩)
    (valid : Raw.Data.inRange .U64 y = true)
    (add : (machineAt p level minimum slice worker base caller o).wrap 3 = AtomicWords.add)
    (paid : Resumed p (time level minimum slice (Mutex.Accept.back u none)) u none a) :
    let m := machineAt p level minimum slice worker base caller o
    ∃ t v d, Requested p (time level minimum slice a) a x d ∧
      Rejoined p (time level minimum slice (d.resume 42 (EchoCounter.word y))) d y v ∧
      t = (raised (declined s u child a) d y).resume 1 10 v ∧ Restored s t q₀ v y ∧
      (Safe m (.running (declined s u child a)) ↔ Safe m (.running t)) := by
  intro m
  obtain ⟨w,d,_,seen,op,request,more⟩ :=
    Refusal.completed hit ok read free input dest wide level minimum base caller o
  have eq := seen.result.symm.trans paid.result
  cases eq
  let r := declined s u child a
  have alone : Only r a := (one.resume (Mutex.Accept.back u none)).resume a
  have step : m.dispatch a = .atomic 2 3 (EchoCounter.op .failed d.resume) := op
  obtain ⟨path,still,fresh,lock,count⟩ := increment alone step add (y := y) cell
  obtain ⟨v,last,rejoin,clock,history,tail,next,stock,slots⟩ := more y valid
  refine ⟨(raised r d y).resume 1 10 v,v,d,request,rejoin,rfl,
    ⟨still.resume v,fresh,lock,count,clock,history,tail,next,stock,slots⟩,path.trans ?_⟩
  rw [still.enabled]
  have finalStep : m.dispatch (d.resume 42 (EchoCounter.word y)) = .next v := last
  rw [finalStep]
  exact single .next (by intro _ h;cases h;rfl)

#print axioms rejected
end FirstPair
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Alone
