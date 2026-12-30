import HostMixedShutdownWorkerTerminalCheck
import HostMixedShutdownWorkerEarlierCounter

/-! Carry the entire return check to an earlier atomic operation
    without varying the saved data or choosing another host reply. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Terminal
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

open WorkerTurn (Mem Config)
variable {p : Schema.Program} {b : Raw.Budget} {e : Continuous.Counter}
    {g : Func} {code : Raw.Block} {sp : Nat → Span} {old y : Int}
    {s : Store} {m : Mutex.Machine}

variable {d n : Nat} {a : Continuous.Counter} {c z : Config} {u : Mem}

theorem earlierExit (paid : d ≤ c.ticks) (ok : Continuous.exit p g b c u = some z) :
    Continuous.exit p g b (Early.prior d c) u = some (Early.prior d z) := by
  have live : (Early.prior d c).live = c.live := rfl
  have saved : (Early.prior d c).saved = c.saved := rfl
  have align : aligned b (Early.prior d c) u = aligned b c u := rfl
  simp only [Continuous.exit,live,saved,align] at ok ⊢
  split at ok <;> try contradiction
  rename_i win top
  rw [top]
  split at ok <;> try contradiction
  rw [top] at ok
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok ⊢
  obtain ⟨t,ready,go⟩ := ok
  refine ⟨t,ready,?_⟩
  split at go <;> try contradiction
  rename_i v advice value effect
  simp only [Option.bind_eq_some_iff] at go ⊢
  obtain ⟨_,good,last⟩ := go
  refine ⟨(),good,?_⟩
  split at last <;> try contradiction
  rename_i status
  have result := Early.step (p := p) (b := b) paid advice (.inr status)
  rw [result.1,status]
  cases last
  exact congrArg some result.2.1

theorem earlierEnding (paid : d ≤ a.after.ticks)
    (ok : ending p b a g code n = some z) :
    ending p b (Early.atomic d a) g code n = some (Early.prior d z) := by
  obtain ⟨slots,c,u,release,one,two,pop,done,cost⟩ := endingFields ok
  have enough : d ≤ (atPC a code 12 (a.after.ticks+5+n)).ticks := by
    change d ≤ a.after.ticks+5+n
    omega
  obtain ⟨run,age⟩ := Early.travel enough pop
  have turn := earlierExit age done
  have same : atPC (Early.atomic d a) code 12 ((Early.atomic d a).after.ticks+5+n) =
      Early.prior d (atPC a code 12 (a.after.ticks+5+n)) := by
    simp only [atPC,EchoStart.cursor,Early.atomic,Early.prior]
    rw [show a.after.ticks-d+5+n = a.after.ticks+5+n-d by omega]
  have clock : (Early.prior d z).ticks = (Early.atomic d a).after.ticks+7+n := by
    simp only [Early.prior,Early.atomic]
    omega
  have release' : WorkerTurn.release g (Early.atomic d a).before.aux = some slots := release
  have mem : state (Early.atomic d a) = state a := rfl
  simp only [ending,release',one,two,Bool.and_self,guard,ite_true,pure,
    Option.bind_eq_bind,Option.bind_some,same,mem,run,turn,clock,beq_self_eq_true]

#print axioms earlierExit
#print axioms earlierEnding

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Terminal
