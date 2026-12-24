import RawRun
import Schema

/-! A raw byte entry point for the control theorem. The primitive policy is
    explicit. A successful check must cover at least one path, every allowed
    finite prefix, and the stated return test. -/
namespace Makoto.S1.Raw
open NativeProof Windows Schema
set_option autoImplicit false
set_option maxHeartbeats 5000000

def little : List UInt8 → Nat
  | [] => 0
  | b::bs => b.toNat + 256 * little bs

def pack (bytes : List UInt8) : CoreBytes.Bytes := (bytes.length,little bytes)

def json (bytes : List UInt8) : Option CoreJson.J := do
  let (tree,[]) ← CoreJson.read 256 (bytes.map fun b => Char.ofNat b.toNat) | none
  return tree

def decode (bytes : List UInt8) : Option Program := do
  let tree ← json bytes
  guard (CoreBytes.encode 256 tree = some (pack bytes))
  Schema.decode tree

abbrev Represents (bytes : List UInt8) := CoreBytes.Projected (pack bytes) Schema.decode

theorem unique {bytes : List UInt8} {p : Program} (ok : decode bytes = some p) :
    ∀ q, Represents bytes q ↔ q = p := by
  simp only [decode,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨tree,_,_,canonical,read⟩ := ok
  have seen : Represents bytes p := ⟨256,tree,by simpa [guard] using canonical,read⟩
  intro q
  exact ⟨fun other => other.unique seen,fun e => e.symm ▸ seen⟩

def test (bytes : List UInt8) (fid : Nat) (b : Budget) (π : Policy) (n : Nat) :=
  match decode bytes with
  | none => false
  | some p =>
    match beginAt machine p fid with
    | none => false
    | some s => decide (b.depth > 0) && check p b π n (erase machine s)

def Guarantees (p : Program) (fid : Nat) (b : Budget) (π : Policy) :=
  b.depth > 0 ∧ ∃ s, beginAt machine p fid = some s ∧
    beginAt source p fid = some (erase machine s) ∧
    Supports machine p b π s ∧
    (∀ xs, finalView machine (run machine p b s xs) = run source p b (erase machine s) xs) ∧
    (∀ xs, rank b s < xs.length → continuing (run machine p b s xs).1 = false) ∧
    ∀ xs, permitted machine p b π s xs →
      (∃ ys, permitted machine p b π s (xs ++ ys) ∧
        Returns machine π (run machine p b s (xs ++ ys))) ∧
      (continuing (run machine p b s xs).1 = false → Returns machine π (run machine p b s xs))

theorem sound {bytes : List UInt8} {fid n : Nat} {b : Budget} {π : Policy}
    (ok : test bytes fid b π n = true) :
    ∃ p, (∀ q, Represents bytes q ↔ q = p) ∧ Guarantees p fid b π := by
  unfold test at ok
  split at ok <;> try contradiction
  rename_i p read
  split at ok <;> try contradiction
  rename_i s entry
  obtain ⟨pos,checked⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨first,every⟩ := universal machine p b π checked
  refine ⟨p,unique read,of_decide_eq_true pos,s,entry,?_,first,projects machine p b s,
    completes machine p b s,?_⟩
  · rw [← initial machine,entry]
    rfl
  intro xs allowed
  refine ⟨every xs allowed,fun ended => ?_⟩
  rcases safe machine p b π checked allowed with final|⟨unfinished,_⟩
  · exact final
  · rw [unfinished] at ended
    contradiction

#print axioms unique
#print axioms sound
end Makoto.S1.Raw
