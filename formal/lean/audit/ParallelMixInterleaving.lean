import audit.ParallelMixSchedule

namespace Makoto.NativeLoops.MixLanes

/-- Memory operations of individual lanes; a loaded word stays in that
lane's local register until used by its store. -/
inductive LaneAccess (count arity : Nat)
  | load (i : Fin count) (k : Fin arity)
  | store (i : Fin count)

namespace LaneAccess

abbrev Registers (count arity : Nat) := Fin count → Fin arity → Word

def setSlot {α : Type} (slots : Fin count → Fin arity → α) (i : Fin count) (k : Fin arity)
    (value : α) : Fin count → Fin arity → α :=
  fun j t => if j = i ∧ t = k then value else slots j t

def stores : List (LaneAccess count arity) → List (Fin count)
  | [] => []
  | .load _ _ :: tail => stores tail
  | .store i :: tail => i :: stores tail

/-- Every operand used at a store was loaded earlier by that lane. -/
def ready (loaded : Fin count → Fin arity → Bool) : List (LaneAccess count arity) → Prop
  | [] => True
  | .load i k :: tail => ready (setSlot loaded i k true) tail
  | .store i :: tail => (∀ k, loaded i k = true) ∧ ready loaded tail

def execute (dst : Nat) (src : Fin arity → Nat) (spec : (Fin arity → Word) → Word)
    (mem : Nat → Word) (regs : Registers count arity) : List (LaneAccess count arity) → Nat → Word
  | [] => mem
  | .load i k :: tail => execute dst src spec mem (setSlot regs i k (mem (src k + i.val))) tail
  | .store i :: tail =>
    execute dst src spec (fun a => if a = dst + i.val then spec (regs i) else mem a) regs tail

private theorem execute_stores {dst : Nat} {src : Fin arity → Nat} (spec : (Fin arity → Word) → Word)
    (safe : MultiMap.Independent dst src count) (trace : List (LaneAccess count arity))
    (unique : (stores trace).Nodup) (loaded : Fin count → Fin arity → Bool)
    (ordered : ready loaded trace) (mem : Nat → Word) (regs : Registers count arity)
    (live : ∀ i ∈ stores trace, ∀ k, loaded i k = true → regs i k = mem (src k + i.val)) :
    execute dst src spec mem regs trace = (stores trace).foldl (MultiMap.step dst src (fun _ => spec)) mem := by
  induction trace generalizing loaded mem regs with
  | nil => rfl
  | cons e tail ih =>
    cases e with
    | load i k =>
      apply ih unique _ ordered
      intro j hj t ht
      by_cases slot : j = i ∧ t = k
      · obtain ⟨rfl, rfl⟩ := slot
        simp [setSlot]
      · simp only [setSlot, if_neg slot] at ht ⊢
        exact live j hj t ht
    | store i =>
      obtain ⟨fresh, tailUnique⟩ := List.nodup_cons.mp unique
      have words : regs i = fun k => mem (src k + i.val) :=
        funext fun k => live i (List.mem_cons_self) k (ordered.1 k)
      simp only [execute, stores, List.foldl_cons, words]
      apply ih tailUnique loaded ordered.2 (MultiMap.step dst src (fun _ => spec) mem i) regs
      intro j hj k hk
      have different : i ≠ j := fun eq => fresh (eq ▸ hj)
      rw [congrFun (MultiMap.preserves_reads safe (fun _ => spec) mem different) k]
      exact live j (List.mem_cons_of_mem i hj) k hk

/-- Even when loads and stores from different workers interleave, every lane
uses the value that the original sequential iteration would read. The store
order may be any permutation of the actual dispatcher's callback ranges. -/
theorem interleaved_eq_sequential {dst : Nat} {src : Fin arity → Nat}
    (apple : Bool) (count grain : Word) (order : (chunks : Word) → List (Fin chunks.toNat))
    (spec : (Fin arity → Word) → Word) (safe : MultiMap.Independent dst src count.toNat)
    (once : ∀ chunks, DispatchAudit.Source.dispatch apple count grain = some chunks →
      ((order chunks).map Fin.val).Perm (List.range chunks.toNat))
    (trace : List (LaneAccess count.toNat arity))
    (covered : (stores trace).Perm (scheduledIndices apple count grain order))
    (ordered : ready (fun _ _ => false) trace) (mem : Nat → Word) (regs : Registers count.toNat arity) :
    execute dst src spec mem regs trace =
      (groupIndices (count := count.toNat) 0 count.toNat (by omega)).foldl (MultiMap.step dst src (fun _ => spec)) mem := by
  have perm := covered.trans (scheduledIndices_perm _ _ _ _ once)
  have unique : (groupIndices (count := count.toNat) 0 count.toNat (by omega : 0 + count.toNat ≤ count.toNat)).Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt eq
    have same := congrArg Fin.val eq
    simp [groupIndices] at same
    omega
  rw [execute_stores spec safe trace (perm.nodup_iff.mpr unique) _ ordered mem regs (by simp)]
  exact MultiMap.order_independent safe (fun _ => spec) perm mem

open Lean in
run_cmd do
  for dependency in ← collectAxioms ``interleaved_eq_sequential do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "unadmitted interleaving assumption {dependency}"

end LaneAccess
end Makoto.NativeLoops.MixLanes
