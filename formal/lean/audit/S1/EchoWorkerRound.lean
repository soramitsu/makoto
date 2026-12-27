import EchoWorkerCode
import EchoReceive

/-! One network receive followed by the sequence of original frame,
    send and shift calls. Retain only the live part of the host output
    and account for the accepted sends before the stop test. -/
namespace Makoto.S1.HostLive.StaticFlow.Worker
open Schema Raw Full Goal EchoBuffer
set_option autoImplicit false
set_option maxHeartbeats 5000000

variable {p : Schema.Program} {f : Func} {obs : Machine.Obs} {xs : List Int} {u : Nat}
    {conn : Int} {bound : Nat} {b : Raw.Budget} {fuel : Nat}

def request (fd : Int) (xs : List Int) (u : Nat) := EchoReceive.site fd (EchoReceive.bytes xs) u

def reply (w : IOState obs) (fd : Int) (xs : List Int) (u : Nat) : Host.Reply :=
  (w.tape 0 (request fd xs u)).val

def bytesAfter (fd : Int) (xs : List Int) (u : Nat) (r : Host.Reply) : List Int :=
  HostBuffers.integers (EchoReceive.output fd (EchoReceive.bytes xs) u r).buf

def after (w : IOState obs) (fd : Int) (xs : List Int) (u : Nat) : IOState obs :=
  ⟨Host.charge (request fd xs u).call.op w.world, Machine.tail w.tape⟩

def accepted (r : Host.Reply) := (HostBuffers.integers r.written).take r.status.toNat

theorem receive (w : IOState obs) (conn : Int) (ready : EchoBuffer.Ready xs u) :
    let r := reply w conn xs u
    EchoReceive.Received xs u r (bytesAfter conn xs u r) := by
  have bytes := EchoReceive.integers_bytes ready.bytes
  have valid : EchoBuffer.Ready (HostBuffers.integers (EchoReceive.bytes xs)) u :=
    bytes.symm ▸ ready
  have read := EchoReceive.window valid (fd := conn) (w.tape 0 (request conn xs u)).property
  rw [bytes] at read
  exact read

structure Batch (p : Schema.Program) (conn : Int) (w : IOState obs) (xs : List Int) (u : Nat)
    (input : Calls.Oracle) (send : Send (IOState obs)) (out : EchoBuffer.Result (IOState obs)) : Prop where
  positive : 0 < (reply w conn xs u).status
  read : let r := reply w conn xs u
    EchoReceive.Received xs u r (bytesAfter conn xs u r)
  calls : let r := reply w conn xs u
    Drain p input send (after w conn xs u) (bytesAfter conn xs u r) (u+r.status.toNat) out

variable {w : IOState obs} {out : EchoBuffer.Result (IOState obs)} {input : Calls.Oracle}
  {send : Send (IOState obs)}

theorem batch (proof : EchoProgram.Release p) (ok : EchoSend.Guarantee p f bound)
    (signed : Data.inRange .I64 conn = true)
    (depth : 0 < b.depth) (steps : bound ≤ b.steps) (enough : 10 * bound + 4 ≤ fuel)
    (base : Meaning) (input : Calls.Oracle) (ready : EchoBuffer.Ready xs u)
    (positive : 0 < (reply w conn xs u).status) :
    ∃ r, Batch p conn w xs u input (Writes p f conn base obs input b fuel) r := by
  have read := receive w conn ready
  obtain ⟨r,trace,_⟩ := drainReady proof ok signed depth steps enough base obs input
    (after w conn xs u) read.ready
  exact ⟨r,positive,read,trace⟩

theorem Batch.account (run : Batch p conn w xs u input send out) :
    let data := accepted (reply w conn xs u)
    0 < data.length ∧ u + data.length ≤ 4096 ∧
    out.attempts ≤ u + data.length ∧ out.sent.length ≤ u + data.length ∧
    out.sent = (EchoBuffer.view xs u ++ data).take out.sent.length ∧
    EchoBuffer.Ready out.buffer out.used ∧
    (out.stop = false → out.used < 4096 ∧ 10 ∉ EchoBuffer.view out.buffer out.used ∧
      out.sent ++ EchoBuffer.view out.buffer out.used = EchoBuffer.view xs u ++ data) := by
  have read := run.read
  obtain ⟨pos,bound,len⟩ := read.positive run.positive
  have safe := run.calls.safe read.ready
  unfold accepted
  dsimp only
  rw [len]
  refine ⟨pos,bound,safe.attempts,safe.bounded,?_,safe.ready,?_⟩
  · rw [← read.appended]
    exact safe.front
  · intro again
    obtain ⟨room,none,same⟩ := safe.resume again
    exact ⟨room,none,same.trans read.appended⟩

#print axioms batch
#print axioms Batch.account
end Makoto.S1.HostLive.StaticFlow.Worker
