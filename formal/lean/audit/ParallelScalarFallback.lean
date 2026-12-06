import audit.ParallelMixCallback

namespace Makoto.NativeLoops.MixLanes

/-- The release index expression uses its dividend directly for an in-bounds
access. In ordinary code the range check precedes the direct index. -/
def callerIndex (checked : Bool) (i len : Word) : Word :=
  if checked || i < len then i else i % (len + if len = 0 then 1 else 0)

private theorem callerIndex_in_range (checked : Bool) {i len : Word} (hi : i < len) :
    callerIndex checked i len = i := by simp [callerIndex, hi]

/-- Scalar loop following the optional bulk call. Operands are loaded from
the current store, including when a destination overlaps a subsequent input.
The group value is obtained from the checked or release instruction listing. -/
def runCallerScalar (checked : Bool) (dst : Nat) (src : Fin arity → Nat)
    (value : (Fin arity → Word) → Word) (lengths : Fin arity → Word)
    (count i : Word) (mem : WordMemory) : Option WordMemory :=
  if h : i < count then
    if checked ∧ ((∃ k, i ≥ lengths k) ∨ i + 1 < i) then none else
      let x := value (fun k => mem (src k + (callerIndex checked i (lengths k)).toNat))
      let dstIndex := dst + (callerIndex checked i count).toNat
      runCallerScalar checked dst src value lengths count (i + 1)
        (fun a => if a = dstIndex then x else mem a)
  else some mem
termination_by count.toNat - i.toNat
decreasing_by
  have := BitVec.lt_def.mp h
  have := tail_advance count i h
  omega

private theorem group_cons (first n : Nat) (fits : first + (n+1) ≤ total) :
    groupIndices first (n+1) fits =
      (⟨first, by omega⟩ : Fin total) :: groupIndices (first+1) n (by omega) := by
  unfold groupIndices
  rw [List.ofFn_succ]
  congr 1
  apply congrArg List.ofFn
  funext k
  exact Fin.ext (by dsimp; omega)

/-- On live slices at least as long as the output, every checked access and
increment succeeds. The release index expression picks the same word. -/
theorem callerScalar_eq_sequential (checked : Bool) (dst : Nat) (src : Fin arity → Nat)
    (value : (Fin arity → Word) → Word) (lengths : Fin arity → Word)
    (count i : Word) (left : Nat) (span : i.toNat + left = count.toNat)
    (valid : ∀ k, count ≤ lengths k) (mem : WordMemory) :
    runCallerScalar checked dst src value lengths count i mem =
      some ((groupIndices i.toNat left (Nat.le_of_eq span)).foldl
        (MultiMap.step dst src (fun _ => value)) mem) := by
  induction left generalizing i mem with
  | zero =>
    have done : ¬ i < count := by intro h; have := BitVec.lt_def.mp h; omega
    rw [runCallerScalar, dif_neg done]
    simp [groupIndices]
  | succ n ih =>
    have h : i < count := BitVec.lt_def.mpr (by omega)
    have reached : ∀ k, i < lengths k := fun k =>
      BitVec.lt_def.mpr (Nat.lt_of_lt_of_le (BitVec.lt_def.mp h) (BitVec.le_def.mp (valid k)))
    have hi := BitVec.lt_def.mp h
    have advance := tail_advance count i h
    have check : ¬ (checked ∧ ((∃ k, i ≥ lengths k) ∨ i + 1 < i)) := by
      rintro ⟨_, ⟨k, bad⟩ | wraps⟩
      · exact Nat.not_le_of_lt (BitVec.lt_def.mp (reached k)) (BitVec.le_def.mp bad)
      · have := BitVec.lt_def.mp wraps
        omega
    rw [runCallerScalar, dif_pos h, if_neg check,
      ih (i + 1) (by omega) _, group_cons, List.foldl_cons]
    simp only [callerIndex_in_range checked h, callerIndex_in_range checked (reached _)]
    congr 3

open Lean in
run_cmd do
  for dep in ← collectAxioms ``callerScalar_eq_sequential do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dep do
      throwError "unexpected scalar loop assumption {dep}"

end Makoto.NativeLoops.MixLanes
