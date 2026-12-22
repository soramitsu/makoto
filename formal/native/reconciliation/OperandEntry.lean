import OperandMachine
import CarryRows
import ExecutionRepliesRows

/-! Instantiation with the actual projected helper programs. Failure of
the outer condition skips the inner decoder. Entry to an execution
routine additionally requires the selected path and normal replies. -/
namespace NiuePay.OperandEntry
open OperandPlan OperandMachine OperandCorpus
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def sail : Bank := ⟨ExecutionCarry.sail,ExecutionReplies.fromSail⟩
def emitted : Bank := ⟨ExecutionCarry.emitted,ExecutionReplies.fromC⟩

theorem banks : emitted = sail := by
  unfold emitted sail
  rw [ExecutionCarry.paired,ExecutionReplies.same]

def op (e : Scalar.Inputs) := (Scalar.field e 29 1 (by decide)).src
def mode (e : Scalar.Inputs) := (Scalar.field e 12 4 (by decide)).src
def imm (e : Scalar.Inputs) : BitVec 8 :=
  let atBit := fun n (h : 0 < 1 ∧ n+1 ≤ 32) => (Scalar.field e n 1 h).src
  (((((((atBit 18 (by decide) ++
   atBit 17 (by decide)) ++
   atBit 16 (by decide)) ++
   atBit 9 (by decide)) ++
   atBit 8 (by decide)) ++
   atBit 7 (by decide)) ++
   atBit 6 (by decide)) ++
   atBit 5 (by decide))

def copies (e : Scalar.Inputs) := (if (e.active "datasize" 1).val == 0 then 128 else 64) / 64

def readVector (r : Registers) (e : Scalar.Inputs) (v : BitVec 64) :=
  vector false r (op e) (mode e) (imm e) = .supplied (.word 64 v.toNat)

theorem expansion (r : Registers) (e : Scalar.Inputs) (v : BitVec 64)
    (shared : e.simd = simd false r) (ok : readVector r e v) :
    (Scalar.Corpus.shape109.run e trivial).dst =
      some (.word (64 * copies e) (v.replicate (copies e)).toNat) := by
  rw [Scalar.exact_value]
  have h : e.simd (op e) (mode e) (imm e) = v := by
    rw [shared]
    exact normal_vector _ _ _ _ _ ok false
  let x := e.simd (op e) (mode e) (imm e)
  change some (ExecutionOperands.Argument.word (α := Unit) (64 * copies e)
    (x.replicate (copies e)).toNat) = _
  unfold x
  rw [h]

def vectorReady (r : Registers) (p : Program) (ok : usable (context sail false r) p.1) :=
  Formula.scalar Scalar.Corpus.shape109 ∈ p.2 →
    ∃ v, readVector r (OperandClosure.inputs (install (context sail false r) p.1 ok) false) v

def stable (r : Registers) (t : ExecutionWrites.Trace) :=
  ∃ j v, j < t.events.length ∧ ∀ u w : Int,
    ExecutionWrites.observe (DefinedReplies.total (environment sail false r) u) false t = some (j,v) ∧
    ExecutionWrites.observe (DefinedReplies.total (environment emitted true r) w) true t = some (j,v)

theorem complete (r : Registers) (p : Program)
    (lhs : admissible (context sail false r) p) (ok : backed sail r p)
    (normal : vectorReady r p lhs.choose) :
    (∃ rhs : admissible (context emitted true r) p, ∃ vs, vs.length = p.2.length ∧
      invoke (context sail false r) p lhs false = some vs ∧
      invoke (context emitted true r) p rhs true = some vs) ∧
    (∀ t, Formula.writes t ∈ p.2 → stable r t) ∧
    (∀ s ∈ p.1, stable r s.t) ∧
    (Formula.scalar Scalar.Corpus.shape109 ∈ p.2 →
      let e := OperandClosure.inputs (install (context sail false r) p.1 lhs.choose) false
      ∃ v, readVector r e v ∧ (Scalar.Corpus.shape109.run e trivial).dst =
        some (.word (64 * copies e) (v.replicate (copies e)).toNat)) := by
  refine ⟨supplied sail emitted banks r p lhs,?_,?_,?_⟩
  · intro t mem
    exact assigned sail emitted banks r t (ok.2 t mem) (lhs.choose_spec _ mem)
  · intro s mem
    exact assigned sail emitted banks r s.t (ok.1 s mem) (lhs.choose _ mem)
  · intro mem
    obtain ⟨v,h⟩ := normal mem
    exact ⟨v,h,expansion _ _ _ rfl h⟩

theorem condition (r : Registers) (c : Bool) :
    EntryCondition.testGate r.flags c = some (context sail false r).frame.passed :=
  EntryCondition.checked _ _

#print axioms banks
#print axioms expansion
#print axioms complete
#print axioms condition
end NiuePay.OperandEntry
