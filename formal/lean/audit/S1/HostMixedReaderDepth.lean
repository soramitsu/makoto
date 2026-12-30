import HostMixedReaderEntry
import EchoParentRead

/-! A nested configuration read can suspend main only if the first
    return restored its stack allowance. Preserve the sum of available
    and suspended frames along a successful host execution. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader
variable {p : Schema.Program} {obs : Machine.Obs} {f g : Schema.Func}
    {b u : Raw.Budget} {c z : Raw.Config Raw.Window}
    {s : Machine.Memory obs} {o : Heap.Oracle} {n k : Nat}
    {up : Calls.Nest.Parent} {m : Calls.State}
    {d : Machine.Change obs} {out : Machine.Nest.AnswerOf Raw.Window obs}

namespace Limit
variable {bs : List UInt8} {req : HostBox.Request obs} {r : Sample obs}

theorem performed {stmt : StmtKind} (run : Machine.perform p s stmt = .ok d) :
    d.data.calls.depth = s.calls.depth := by
  unfold Machine.perform at run
  split at run
  · split at run <;> try contradiction
    split at run <;> try contradiction
    cases run
    rfl
  cases localStep : Calls.perform p s.calls stmt <;> rw [localStep] at run <;> try contradiction
  cases run
  exact (Calls.keepsBottom localStep).2

private theorem branching {operand : Schema.Operand}
    (run : Machine.ordinary s (Calls.branch s.calls operand) = .ok d) :
    d.data.calls.depth = s.calls.depth := by
  cases br : Calls.branch s.calls operand <;> rw [br] at run <;> try contradiction
  simp only [Calls.branch,bindOk,reqOk,pureOk] at br
  obtain ⟨_,_,_,_,rfl⟩ := br
  cases run
  rfl

theorem height {stack : Raw.Spine Raw.Window}
    (run : effectAt Raw.machine (Machine.engine obs) p f s stack = .ok d) :
    d.data.calls.depth = s.calls.depth := by
  unfold effectAt at run
  split at run <;> try contradiction
  · split at run
    · exact performed run
    · cases run; rfl
  · exact branching run
  · cases run; rfl

theorem depth (run : drive Raw.machine (Machine.engine obs) p f b n c s = .success out) :
    out.memory.calls.depth = s.calls.depth := by
  induction n generalizing c s out with
  | zero => contradiction
  | succ n ih =>
    rw [drive] at run
    dsimp only at run
    split at run <;> try contradiction
    split at run <;> try contradiction
    rename_i d did
    have here := height did
    split at run <;> try contradiction
    split at run <;> try contradiction
    · cases tail : drive Raw.machine (Machine.engine obs) p f b n
          (Raw.step Raw.machine p b d.advice c).state d.data with
      | rejected => rw [tail] at run; contradiction
      | success q =>
        rw [tail] at run
        cases run
        exact (ih tail).trans here
    · split at run <;> try contradiction
      cases run
      exact here

theorem restored (h : Ran p req r) :
    (receive r.frame r.answer).room = r.budget.depth := by
  have eq := depth h.run
  have finish := (ReturnSlots.slotsPreserved h.run).2
  have alone : r.answer.memory.calls.saved = [] :=
    List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp finish).1).1).1
  simp only [initial,Calls.boot,Calls.State.depth,alone,List.length_nil] at eq
  have deep := h.deep
  change r.answer.memory.calls.room+1 = r.budget.depth
  omega

#print axioms performed
#print axioms height
#print axioms depth
#print axioms restored
end Limit
end Reader
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
