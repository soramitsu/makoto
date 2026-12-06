import audit.ParallelDispatch
import audit.ParallelMixMemory

namespace Makoto.NativeLoops.MixLanes

open DispatchAudit

private structure Interval (total : Word) where
  first : Word
  len : Word
  fits : first.toNat + len.toNat ≤ total.toNat

private def workerInterval (count chunks : Word) (k : Fin chunks.toNat) : Interval count :=
  let index := BitVec.ofNat 64 k.val
  let interval := Source.worker count chunks index
  have valid : index < chunks := by
    have fits := Nat.lt_trans k.isLt chunks.isLt
    simp [index, BitVec.lt_def, Nat.mod_eq_of_lt fits]
  ⟨interval.1, interval.2, (worker_bounds count chunks index valid).2.2.2⟩

private def scalarInterval (count : Word) : Interval count :=
  let interval := Source.scalar count
  ⟨interval.1, interval.2, by simp [interval, scalar_matches]⟩

/-- Execute the emitted dispatcher. Each callback receives its global start
and length. The ordered list gives the worker completion order on the dispatch
branch. The scalar branch invokes the same callback once. -/
def runDispatch (apple : Bool) (count grain : Word) (order : (chunks : Word) → List (Fin chunks.toNat))
    (callback : (first len : Word) → first.toNat + len.toNat ≤ count.toNat → (Nat → Word) → Nat → Word)
    (mem : Nat → Word) : Nat → Word :=
  match Source.dispatch apple count grain with
  | none =>
    let s := scalarInterval count
    callback s.first s.len s.fits mem
  | some chunks =>
    (order chunks).foldl (fun m k =>
      let s := workerInterval count chunks k
      callback s.first s.len s.fits m) mem

private theorem group_values (first len : Nat) (fits : first + len ≤ total) :
    (groupIndices first len fits).map Fin.val = List.range' first len := by
  apply List.ext_getElem
  · simp [groupIndices]
  · intro i hi hj
    simp [groupIndices]

private theorem perm_of_values {xs ys : List (Fin n)}
    (same : (xs.map Fin.val).Perm (ys.map Fin.val)) : xs.Perm ys := by
  let decode (k : Nat) : Option (Fin n) := if h : k < n then some ⟨k, h⟩ else none
  have restore (l : List (Fin n)) : (l.map Fin.val).filterMap decode = l := by
    induction l with
    | nil => rfl
    | cons k ks ih => simp [decode, k.isLt, ih]
  simpa only [restore] using same.filterMap decode

private def workerIndices (count chunks : Word) (k : Fin chunks.toNat) : List (Fin count.toNat) :=
  let s := workerInterval count chunks k
  groupIndices s.first.toNat s.len.toNat s.fits

/-- The ordered concatenation of the raw callback intervals. -/
def scheduledIndices (apple : Bool) (count grain : Word) (order : (chunks : Word) → List (Fin chunks.toNat)) :
    List (Fin count.toNat) :=
  match Source.dispatch apple count grain with
  | none =>
    let s := scalarInterval count
    groupIndices s.first.toNat s.len.toNat s.fits
  | some chunks => (order chunks).flatMap (workerIndices count chunks)

theorem scheduledIndices_perm (apple : Bool) (count grain : Word) (order : (chunks : Word) → List (Fin chunks.toNat))
    (once : ∀ chunks, Source.dispatch apple count grain = some chunks →
      ((order chunks).map Fin.val).Perm (List.range chunks.toNat)) :
    (scheduledIndices apple count grain order).Perm (groupIndices 0 count.toNat (by omega)) := by
  unfold scheduledIndices
  cases selected : Source.dispatch apple count grain with
  | none => exact List.Perm.refl _
  | some chunks =>
    have mapped (k : Fin chunks.toNat) :
        (workerIndices count chunks k).map Fin.val = visited count chunks k.val :=
      group_values _ _ (workerInterval count chunks k).fits
    apply perm_of_values
    rw [List.map_flatMap, group_values, ← List.range_eq_range']
    simpa only [mapped, List.flatMap_map, Function.comp_def] using
      dispatch_covers apple count grain chunks selected (once chunks selected)

/-- Replacing each complete emitted callback by its original scalar iterations
preserves the whole memory for every permissible worker order. All iterations
refer to the original slice bases, including those in later chunks. -/
theorem dispatch_eq_sequential {dst : Nat} {src : Fin arity → Nat}
    (apple : Bool) (count grain : Word) (order : (chunks : Word) → List (Fin chunks.toNat))
    (callback : (first len : Word) → first.toNat + len.toNat ≤ count.toNat → (Nat → Word) → Nat → Word)
    (spec : (Fin arity → Word) → Word) (safe : MultiMap.Independent dst src count.toNat)
    (once : ∀ chunks, Source.dispatch apple count grain = some chunks →
      ((order chunks).map Fin.val).Perm (List.range chunks.toNat))
    (correct : ∀ first len fits mem, callback first len fits mem =
      (groupIndices first.toNat len.toNat fits).foldl (MultiMap.step dst src (fun _ => spec)) mem)
    (mem : Nat → Word) :
    runDispatch apple count grain order callback mem =
      (groupIndices (count := count.toNat) 0 count.toNat (by omega)).foldl
        (MultiMap.step dst src (fun _ => spec)) mem := by
  calc
    _ = (scheduledIndices apple count grain order).foldl (MultiMap.step dst src (fun _ => spec)) mem := by
      unfold runDispatch scheduledIndices
      split
      · apply correct
      · rw [List.foldl_flatMap]
        simp only [workerIndices, correct]
    _ = _ := MultiMap.order_independent safe (fun _ => spec) (scheduledIndices_perm _ _ _ _ once) mem

open Lean in
run_cmd do
  for dep in ← collectAxioms ``dispatch_eq_sequential do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dep do
      throwError "dispatch_eq_sequential depends on unadmitted assumption {dep}"

end Makoto.NativeLoops.MixLanes
