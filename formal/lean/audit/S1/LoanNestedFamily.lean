import LoanNestedDerive

/-! Unbounded family of substitutions at the inner site. An instance
still needs its own authenticated goals and a match to the decoded
program. No proof of an existential loop invariant is requested here. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Steps
open Sequence.Certificates.NestedReceipt
open Control
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

theorem Pass.down {n k i} (p : Pass n k i) : Advance n k i := by
  cases which : decide (k-1 > 0) with
  | false => exact p.resume which
  | true => exact p.leave which

theorem Join.seq {a b : Code} (first : Join a) (second : Join b) : Join (.seq a b) := by
  intro q n k i r s pass ready leave resume
  apply first (r := r) pass ready
  · exact fun _ _ h => second (r := r) pass h leave resume
  · exact resume

theorem Join.choose {a b : Code} (yes : Join a) (no : Join b) :
    Join (.seq (.run [.positive 8 2]) (.branch 8 a b)) := by
  intro q n k i r s pass ready leave resume
  obtain ⟨arg,arr,left,total⟩ := ready
  refine ⟨k-1,left,⟨.Int .U8,rfl,rfl,pass.after.output⟩,⟨by decide,.Bool,rfl,rfl⟩,
    decide (k-1 > 0),⟨rfl,rfl⟩,?_⟩
  split
  · exact yes (r := r) pass ⟨arg,arr,left,total⟩ leave resume
  · exact no (r := r) pass ⟨arg,arr,left,total⟩ leave resume

inductive Fragment where
  | skip | dispatch | innerLoop | resume
  | seq (first second : Fragment)
  | choose (yes no : Fragment)

def emit : Fragment → Code
  | .skip => .skip
  | .dispatch => .run [.dispatch]
  | .innerLoop => inner
  | .resume => .jump false 0
  | .seq a b => .seq (emit a) (emit b)
  | .choose a b => .seq (.run [.positive 8 2]) (.branch 8 (emit a) (emit b))

theorem family (f : Fragment) : Join (emit f) := by
  induction f with
  | skip => exact fun pass ready leave _ => leave _ pass.down ready
  | innerLoop => exact nested
  | resume => exact fun pass ready _ resume => resume _ pass.down ready
  | dispatch =>
    intro q n k i r s pass ready leave _
    obtain ⟨arg,arr,left,total⟩ := ready
    refine ⟨r.write.a,r.write.b,r.write.c,r.write.d,⟨rfl,arr⟩,?_⟩
    exact leave _ pass.down ⟨arg,rfl,left,total⟩
  | seq _ _ ih jh => exact Join.seq ih jh
  | choose _ _ ih jh => exact Join.choose ih jh

theorem substitution {raw : Windows.CoreBytes.Bytes} {p : Schema.Program} {id limit : Nat}
    (read : Windows.CoreBytes.Projected raw Schema.decode p) (link : Interface p)
    (declared : layout p id = some fields) (f : Fragment)
    (decoded : decode p id limit = some (sequence (emit f)))
    (accepted : suffix) {n : Nat} (fit : n ≤ 255) (r : Input) (o : Nat → Choice) :
    ∀ q, Windows.CoreBytes.Projected raw Schema.decode q →
      Good q id limit (argument n r.value) (contract n r.write.value) o := by
  intro q data
  exact from_bytes read link (derive declared decoded (family f) accepted fit r) q data _ rfl o

#print axioms Join.seq
#print axioms Join.choose
#print axioms family
#print axioms substitution
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Steps
