import Headroom
import Totals

namespace NiuePay.Batch

private theorem prefixRoom {t u : Totals} {rows : List Row} {extra : Nat}
    (run : Accepted step t rows u) (room : Headroom t (rows.length + extra)) :
    Headroom u extra := by
  induction run generalizing extra with
  | nil => simpa using room
  | snoc _ commit ih =>
    rw [List.length_append, List.length_singleton, Nat.add_assoc, Nat.add_comm 1 extra] at room
    exact roomRemaining (ih room) commit

private theorem noRefusal {t : Totals} {r : Row} {code left : Nat}
    (good : r.valid) (room : Headroom t left) (positive : 0 < left)
    (failed : Failure t r code) : False := by
  obtain ⟨amounts, flags⟩ := good
  cases failed with
  | mismatch bad => exact bad amounts
  | maintenance k bad =>
    rcases flags with ⟨_, ok⟩ | ⟨other, _⟩
    · exact bad ok
    · simp [other] at k
  | payment k bad =>
    rcases flags with ⟨other, _⟩ | ⟨_, ok⟩
    · simp [other] at k
    · exact bad ok
  | kind bad => rcases flags with ⟨k, _⟩ | ⟨k, _⟩ <;> simp [k] at bad
  | counter full | amount full =>
    simp only [BitVec.toNat_eq] at full
    unfold Headroom at room
    omega

/-- Each committed row spends at most one reserved unit. Even the first
unprocessed row therefore has enough capacity to rule out a refusal. -/
theorem validBatch {n : Lengths} {t : Totals} {rows : List Row} {out : Outcome Totals} {extra : Nat}
    (shape : n.valid) (size : rows.length = n.kind.toNat) (post : BatchPost n t rows out)
    (valid : ∀ r ∈ rows, r.valid) (room : Headroom t (rows.length + extra)) :
    out.accepted = n.kind ∧ out.code = 0 ∧ Headroom out.totals extra := by
  rcases post.shape with ⟨bad, _⟩ | ⟨_, done, rest, rfl, used, accepted, stop⟩
  · exact (bad shape).elim
  rw [List.length_append, Nat.add_assoc] at room
  have left := prefixRoom accepted room
  cases rest with
  | nil =>
    rw [List.append_nil] at size
    exact ⟨BitVec.eq_of_toNat_eq (used.symm.trans size), stop, by simpa using left⟩
  | cons r tail =>
    obtain ⟨_, _, row, read, failure⟩ := post.refused stop.1 (fun h => post.invalid.mp h shape)
    have good := valid row (List.mem_of_getElem? read)
    exact (noRefusal good left (Nat.add_pos_left (by simp) extra) failure).elim

#print axioms validBatch
end NiuePay.Batch
