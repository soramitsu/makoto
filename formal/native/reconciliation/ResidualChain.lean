import ResidualCarry
import ResidualCall

namespace NiuePay.A64.Residual.Chain
open NiuePay.Batch Bytes Arguments
open DeltaStream (observe)
set_option autoImplicit false
set_option maxHeartbeats 5000000

def invoke : Invoke := fun m x sp =>
  (Execution.call Physical.addressed m x sp).map fun r => (r.1, r.2.after)

theorem one : Correct invoke := by
  intro base m s p initial ready
  obtain ⟨before, framed⟩ := carry initial p.mem
  have abi : Convention (prepare base m p.mem) p.x p.sp p.last p.args := Arguments.stable ready.abi (by rw [ready.ledger]; exact framed)
    (Stores.stack p.sp ready.stack framed)
  have placed : Stores.Layout (prepare base m p.mem) (p.x 0) p.sp s
      p.args.bases p.args.lengths p.data := by
    rw [ready.ledger]
    exact ⟨before, fun _ => Stores.stableColumns ready.backing ready.columns framed,
      fun _ => ready.columns, ready.stack⟩
  obtain ⟨_, result, call, _, post, pub, _⟩ := Execution.linked abi placed
  refine ⟨result.out, result.after, ?_, ?_, ?_⟩
  · rw [invoke, call]
    rfl
  · rw [← ready.ledger]
    exact pub.bytes
  · exact (post.shape.resolve_left (fun h => h.1 ready.shape)).2

/-- Each new descriptor image supplies all non-ledger memory. The
machine receives the preceding byte writes as its actual opening
ledger. A nonzero return stops the chain before the next call. -/
theorem linkedChunks {base : Word} {m : Memory} {s : Totals}
    (initial : Stores.RecordAt m base s) (k : Nat) (parts : List Part)
    (ready : ∀ part ∈ parts, Ready base part) :
    ∃ after, drive invoke base m k parts =
      some (observe s k (parts.map Part.rows).flatten, after) ∧
      Stores.RecordAt after base (observe s k (parts.map Part.rows).flatten).totals :=
  compose one initial k parts ready

#print axioms one
#print axioms linkedChunks
end NiuePay.A64.Residual.Chain
