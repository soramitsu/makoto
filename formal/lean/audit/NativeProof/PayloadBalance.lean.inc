import PayloadPredict
import PayloadRead

/-!
Lift a selected bucket edit to the whole table. Include the argument
owners for future calls in the invariant. Release order matters for
execution. A permutation is used only to account for the owners.
-/
namespace NativeProof.PayloadBalance
open PayloadC (Raw)
open PayloadPredict (Chains)
open PayloadEdits (entries)
open PayloadFlow (fields Log)
open PayloadPool (Owns drain)
open PayloadRead (inventory)
open GrowHeap (Heap)
open TableArena (Blocks Covers)
open TableHeap (Data)
open TableReplay (Input)
open TableABI (Stored)
open HistoryTable (TableState)
open SearchRead (bucket find)

def view (bs : Blocks) : Chains := fun i => entries (bs i)

def flatten (cs : Chains) : List Raw :=
  (DropC.indices DropC.program).flatMap (fun i => fields (cs i))

theorem inventory_eq (bs : Blocks) : inventory bs = flatten (view bs) := rfl

private theorem commute (x y z : List Raw) : (x ++ (y ++ z)).Perm (y ++ (x ++ z)) := by
  rw [← List.append_assoc, ← List.append_assoc]
  exact List.perm_append_comm.append_right _

private theorem expand (f g : Fin 4 → List Raw) (i : Fin 4) (a b : List Raw)
    (change : (a ++ f i).Perm (b ++ g i)) (other : ∀ j, j ≠ i → f j = g j)
    (ids : List (Fin 4)) (once : ids.Nodup) (mem : i ∈ ids) :
    (a ++ ids.flatMap f).Perm (b ++ ids.flatMap g) := by
  induction ids with
  | nil => simp at mem
  | cons j js ih =>
    obtain ⟨fresh, nodup⟩ := List.nodup_cons.mp once
    rw [List.flatMap_cons, List.flatMap_cons]
    by_cases here : j = i
    · subst j
      have same : js.flatMap f = js.flatMap g := by
        clear ih nodup once mem
        induction js with
        | nil => rfl
        | cons k ks tail =>
          simp only [List.mem_cons, not_or] at fresh
          rw [List.flatMap_cons, List.flatMap_cons, other k (Ne.symm fresh.1), tail fresh.2]
      rw [same, ← List.append_assoc, ← List.append_assoc]
      exact change.append_right _
    · have rest := ih nodup ((List.mem_cons.mp mem).resolve_left (Ne.symm here))
      rw [other j here]
      exact (commute _ _ _).trans ((rest.append_left _).trans (commute _ _ _))

variable {bank pool h : Heap} {bs blocks : Blocks} {t : TableState}
  {x : Input} {d : Data} {l : Log} {later : List Raw}

theorem partition (before : Covers (BucketLayout.pair (Stored bank)) h bs t)
    (actual : PayloadPredict.next t (view bs) x d = (view blocks, l)) :
    (PayloadInput.args x d ++ inventory bs).Perm (l.releases ++ inventory blocks) := by
  let i := bucket x.key
  let pos := find (t.buckets i) x.key
  let ok := (HistoryTable.space (t.buckets i).length (t.capacity i) true (decide (x.failAt = 1))).ok
  let r := PayloadFlow.edit x d (view bs i) pos ok
  have eq : ((fun j => if j = i then r.1 else view bs j), r.2) = (view blocks, l) := actual
  rw [Prod.mk.injEq] at eq
  have sel : view blocks i = r.1 := by simp only [← eq.1, ↓reduceIte]
  have valid (j : Nat) (atIndex : pos = some j) : j < (view bs i).length := by
    rw [view, PayloadEdits.count (before.stored i)]
    exact (SearchRead.found _ _ _ atIndex).1
  rw [inventory_eq, inventory_eq, flatten, flatten, ← eq.2]
  apply expand _ _ i
  · rw [sel]
    exact PayloadFlow.conserved x d (view bs i) pos ok valid
  · intro j ne
    simp only [← eq.1, if_neg ne]
  · decide
  · exact (show ∀ j : Fin 4, j ∈ DropC.indices DropC.program by decide) i

-- An owner can be returned after the callee's drops and before the
-- caller's drops. At that point its original allocation is still live.
theorem transfer (before : Covers (BucketLayout.pair (Stored bank)) h bs t)
    (actual : PayloadPredict.next t (view bs) x d = (view blocks, l))
    (owns : Owns bank pool (inventory bs ++ (PayloadInput.args x d ++ later))) :
    ∃ mid after,
      drain pool l.inside = some mid ∧
      Owns bank mid (l.caller ++ (inventory blocks ++ later)) ∧
      drain mid l.caller = some after ∧
      Owns bank after (inventory blocks ++ later) := by
  have p := (partition before actual).append_right later
  rw [List.append_assoc, List.append_assoc l.releases] at p
  have all := PayloadPool.permute owns ((commute _ _ _).trans p)
  rw [Log.releases, List.append_assoc] at all
  obtain ⟨mid, inside, active, _⟩ := PayloadPool.consume all
  obtain ⟨after, caller, result, _⟩ := PayloadPool.consume active
  exact ⟨mid, after, inside, active, caller, result⟩

run_cmd do
  checkNativeProofAxioms ``inventory_eq
  checkNativeProofAxioms ``partition
  checkNativeProofAxioms ``transfer

end NativeProof.PayloadBalance
