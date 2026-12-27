import EchoDrainSafe
import HostEchoSendTyped
import EchoProgramRelease

/-! A successful application consumes exactly the host tape used by
    the original send_all machine. Pass its remaining tape and changed
    world to the next invocation, including on a short write. -/
namespace Makoto.S1.HostLive.StaticFlow.Worker
open Schema Raw Full Goal EchoBuffer
set_option autoImplicit false
set_option maxHeartbeats 4000000

structure IOState (obs : Machine.Obs) where
  world : Effects.World
  tape : Machine.Tape obs

def Writes (p : Schema.Program) (f : Func) (conn : Int) (base : Meaning)
    (obs : Machine.Obs) (input : Calls.Oracle) (b : Raw.Budget) (fuel : Nat) : Send (IOState obs) :=
  fun w xs k t sent =>
    letI := HostQuestions.Fixed.extend p obs base
    ∃ c s out, Raw.beginAt machine p 5 = some c ∧
      Calls.prepare p f (EchoSend.args conn xs k) = some s ∧
      drive machine (Machine.engine obs) p f b fuel c ⟨Calls.boot f 5 s b input,w.world,w.tape⟩ = .success out ∧
      Full.Correct machine (Machine.engine obs) p f b c ⟨Calls.boot f 5 s b input,w.world,w.tape⟩ out ∧
      t = ⟨out.memory.world,out.memory.tape⟩ ∧ out.value = number sent .Usize ∧
      (image (Goal.slot out.memory.calls.live.store 3)).children[1]? = some (.int sent) ∧
      Promises p f (EchoSend.args conn xs k) out.memory.calls.live.store out.value

variable {p : Schema.Program} {f : Func} {conn : Int} {bound : Nat}
    {b : Raw.Budget} {fuel : Nat} {xs : List Int} {u : Nat}

theorem writes (ok : EchoSend.Guarantee p f bound) (signed : Data.inRange .I64 conn = true)
    (depth : 0 < b.depth) (steps : bound ≤ b.steps) (enough : 10 * bound + 4 ≤ fuel)
    (base : Meaning) (obs : Machine.Obs) (input : Calls.Oracle) :
    Sends (Writes p f conn base obs input b fuel) := by
  intro w xs k bytes size small
  obtain ⟨s,limit,c,store,out,start,prep,ran,trace,result,ack,post⟩ :=
    ok conn xs k signed bytes size small base obs input w.world b depth steps fuel enough w.tape
  exact ⟨_,s,⟨c,store,out,start,prep,ran,trace,rfl,result,ack,post⟩,limit⟩

theorem drainReady (proof : EchoProgram.Release p) (ok : EchoSend.Guarantee p f bound)
    (signed : Data.inRange .I64 conn = true)
    (depth : 0 < b.depth) (steps : bound ≤ b.steps) (enough : 10 * bound + 4 ≤ fuel)
    (base : Meaning) (obs : Machine.Obs) (input : Calls.Oracle)
    (w : IOState obs) (ready : EchoBuffer.Ready xs u) :
    ∃ out, Drain p input (Writes p f conn base obs input b fuel) w xs u out ∧
      EchoBuffer.Safe xs u out ∧ (out.stop = false → out.sent.length + out.used = u) := by
  obtain ⟨out,trace⟩ := drain proof.program.evidence.frame proof.program.evidence.shift
    (writes ok signed depth steps enough base obs input) input w ready
  have safe := trace.safe ready
  exact ⟨out,trace,safe,safe.conserved ready⟩

#print axioms writes
#print axioms drainReady
end Makoto.S1.HostLive.StaticFlow.Worker
