import EchoWorkerNetwork
import EchoReceiveCode

/-! Starting from an active worker store, use the actual branch and
    returned tape of the receive instructions for the inner call trace.
    A nonpositive reply leaves the live prefix untouched. -/
namespace Makoto.S1.HostLive.StaticFlow.Worker
open Schema Raw Full Goal
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {p : Schema.Program} {f g : Func} {span : Schema.Span}
    {obs : Machine.Obs} {xs : List Int} {u : Nat} {m : Calls.State} {s : Store}
    {conn : Int} {bound : Nat} {b : Raw.Budget} {fuel : Nat}

def Receives (p : Schema.Program) (span : Schema.Span) (m : Calls.State) (s : Store)
    (conn : Int) (w : IOState obs) (xs : List Int) (u : Nat) (t : Store) : Prop :=
  let r := reply w conn xs u
  let next := after w conn xs u
  EchoReceive.Trace p (EchoReceive.path span (decide (r.status ≤ 0)))
    ⟨Machine.put m s,w.world,w.tape⟩ ⟨Machine.put m t,next.world,next.tape⟩ ∧
  EchoReceive.Result conn (EchoReceive.bytes xs) u r t ∧
  t.locals[4]? = some (EchoParse.input (bytesAfter conn xs u r))

theorem encoded (bs : Host.Bytes) : HostLive.encode bs = EchoParse.input (HostBuffers.integers bs) := by
  simp [HostLive.encode,EchoParse.input,HostBuffers.integers,List.map_map,Function.comp_def]

theorem dispatch (proof : EchoProgram.Release p) (ok : EchoSend.Guarantee p g bound)
    (site : EchoReceive.Site p f span) (active : m.live.fid = 7) (views : m.live.views = [])
    (params : EchoReceive.InputsOK s conn (EchoReceive.bytes xs) u) (bytes : EchoParse.Bytes xs)
    (depth : 0 < b.depth) (steps : bound ≤ b.steps) (enough : 10 * bound + 4 ≤ fuel)
    (base : Meaning) (input : Calls.Oracle) (w : IOState obs) :
    let r := reply w conn xs u
    let send := Writes p g conn base obs input b fuel
    ∃ t, Receives p span m s conn w xs u t ∧
      ((r.status ≤ 0 ∧ t.locals[5]? = some (number u .Usize) ∧
        EchoBuffer.view (bytesAfter conn xs u r) u = EchoBuffer.view xs u) ∨
       (0 < r.status ∧ t.locals[16]? = some (number r.status.toNat .U64) ∧
        ∃ out, Batch p conn w xs u input send out ∧
          out.sent.length ≤ u+r.status.toNat ∧
          (out.stop = false → out.sent ++ EchoBuffer.view out.buffer out.used =
            EchoBuffer.view xs u ++ accepted r))) := by
  intro r send
  obtain ⟨t,ran,result⟩ := site.trace active views params w.world w.tape
  refine ⟨t,⟨ran,result,result.array.trans (congrArg some (encoded _))⟩,?_⟩
  have converted := EchoReceive.integers_bytes bytes
  have ready : EchoBuffer.Ready xs u := converted ▸ params.ready
  have received := receive w conn ready
  by_cases positive : 0 < r.status
  · obtain ⟨out,run⟩ := batch proof ok params.signed depth steps enough base input ready positive
    obtain ⟨_,_,_,_,_,_,resume⟩ := run.account
    exact .inr ⟨positive,result.got positive,out,run,(run.calls.safe received.ready).bounded,
      fun again => (resume again).2.2⟩
  · have finish : r.status ≤ 0 := by omega
    have count : t.locals[5]? = some (number (u+r.status.toNat : Nat) .Usize) := result.used
    rw [Int.toNat_eq_zero.mpr finish,Nat.add_zero] at count
    exact .inl ⟨finish,count,received.preserved⟩

#print axioms dispatch
end Makoto.S1.HostLive.StaticFlow.Worker
