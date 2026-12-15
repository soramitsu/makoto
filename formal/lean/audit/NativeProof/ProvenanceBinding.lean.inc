import ProvenanceFresh
import ProvenanceSlab

/-!
Read the owner stream and the physical event stream side by side.
Retain the serial, address and extent of each block. Matching only
the multiset of freed blocks forgets which descriptor released each.
-/
namespace NativeProof.ProvenanceBinding
open Arena (Block Event)
open ProvenanceOwners (Owner)
open ProvenanceOrder (Op Ordered width)
open ProvenanceBook (Book Place emit)
open ProvenanceFresh (issued)

def pair (bank : GrowHeap.Heap) : List Op → List Event → Option (Book × Book)
  | [], [] => some ([], [])
  | .grant a :: xs, .grant b :: es => do
    guard (width bank a = b.size)
    let (starts, ends) ← pair bank xs es
    return ((a, b) :: starts, ends)
  | .free a :: xs, .free b :: es => do
    let (starts, ends) ← pair bank xs es
    return (starts, (a, b) :: ends)
  | _, _ => none

variable {bank : GrowHeap.Heap} {place : Place} {high : Nat} {book : Book}
  {ops : List Op} {es : List Event}

private theorem account (done : emit bank place high book ops = some es) :
    ∃ starts ends, pair bank ops es = some (starts, ends) ∧
      (book ++ starts).Perm ends ∧ starts.map Prod.fst = issued ops := by
  induction ops generalizing high book es with
  | nil =>
    cases book with
    | nil => cases Option.some.inj done; exact ⟨[], [], rfl, .nil, rfl⟩
    | cons => simp [emit] at done
  | cons op xs ih =>
    cases op with
    | grant a =>
      simp only [emit, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at done
      obtain ⟨_, _, base, _, tail, rest, rfl⟩ := done
      obtain ⟨starts, ends, paired, same, names⟩ := ih rest
      refine ⟨(a, ⟨high+1, base, width bank a⟩) :: starts, ends, ?_,
        List.perm_middle.trans same, ?_⟩
      · simp [pair, guard, paired]
      · exact congrArg (List.cons a) names
    | free a =>
      simp only [emit, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at done
      obtain ⟨⟨p, b⟩, found, tail, rest, rfl⟩ := done
      have tag := List.find?_some found
      have eq : p = a := eq_of_beq tag
      subst p
      obtain ⟨starts, ends, paired, same, names⟩ := ih rest
      have move := (List.perm_cons_erase (List.mem_of_find?_eq_some found)).append_right starts
      refine ⟨starts, (a, b) :: ends, ?_, move.trans (same.cons _), names⟩
      simp [pair, paired]

theorem paired {supply : TableHistory.Supply} {n : Nat} {xs : List TableReplay.Input}
    (built : ProvenancePlan.compute supply n xs = some ops)
    (order : Ordered [] ops)
    (unique : (PayloadPool.names (PayloadInput.pending supply n xs)).Nodup)
    (emitted : emit bank place 0 [] ops = some es) :
    ∃ starts ends, pair bank ops es = some (starts, ends) ∧ starts.Perm ends ∧
      starts.map Prod.fst = issued ops ∧ (starts.map Prod.fst).Nodup ∧ (ends.map Prod.fst).Nodup := by
  obtain ⟨starts, ends, log, balance, names⟩ := account emitted
  have once : (starts.map Prod.fst).Nodup := names.symm ▸ ProvenanceFresh.fresh built order unique
  exact ⟨starts, ends, log, balance, names, once, (balance.map Prod.fst).nodup once⟩

-- Reversing only the physical releases is legal for an unlabeled
-- arena. It gives both logical owners the wrong release binding.
private def first := Block.mk 1 384 1
private def second := Block.mk 2 768 1
private def reversed := [Event.grant first, .grant second, .free second, .free first]
private def named := [Op.grant (.payload 9), .grant (.payload 11),
  .free (.payload 9), .free (.payload 11)]

theorem swapped :
    Arena.run Arena.empty reversed = some ⟨2, []⟩ ∧
    pair PayloadFixture.bank named reversed =
      some ([(.payload 9, first), (.payload 11, second)],
        [(.payload 9, second), (.payload 11, first)]) ∧
    ¬ List.Perm ([(Owner.payload 9, first), (.payload 11, second)])
        [(.payload 9, second), (.payload 11, first)] ∧
    emit PayloadFixture.bank ProvenanceSlab.place 0 [] named ≠ some reversed := by decide +kernel

run_cmd do
  checkNativeProofAxioms ``paired
  checkNativeProofAxioms ``swapped

end NativeProof.ProvenanceBinding
