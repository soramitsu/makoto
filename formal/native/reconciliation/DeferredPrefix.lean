import DeferredPlan

/-!
Explain the first rejected row of the serial reference computation.
The million-row bound is used for the initial headroom and to convert
the mathematical prefix length to the word in Exact. The proof never
treats a million rows as one well-shaped batch.
-/
namespace NiuePay.A64.Deferred.Prefix
open NiuePay.Batch
open DeltaStream (Report observe shape)
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

private theorem covered {rows : List Row} {k : Nat} {parts : List Plan.Range}
    (ok : Plan.covers rows.length k parts = true) :
    (Plan.slices rows parts).flatten = rows.drop k := by
  induction parts generalizing k with
  | nil =>
    simp only [Plan.covers, beq_iff_eq] at ok
    simp [Plan.slices, ok]
  | cons pair rest ih =>
    obtain ⟨lo,hi⟩ := pair
    simp only [Plan.covers, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨eq, forward⟩, _⟩, _⟩, _⟩, later⟩ := ok
    subst k
    change ((rows.drop lo).take (hi-lo) :: Plan.slices rows rest).flatten = _
    rw [List.flatten_cons, ih later]
    have skip : (rows.drop lo).drop (hi-lo) = rows.drop hi := by
      rw [List.drop_drop, Nat.add_sub_of_le forward]
    rw [← skip, List.take_append_drop]

theorem flatten {rows : List Row} (size : rows.length = 1000000) :
    (Plan.slices rows Plan.ranges).flatten = rows := by
  have ok : Plan.covers rows.length 0 Plan.ranges = true := size.symm ▸ Plan.schedule.2
  exact (covered ok).trans List.drop_zero

structure Refusal (rows : List Row) (report : Report) : Prop where
  inside : report.accepted < rows.length
  valid : ∀ r ∈ rows.take report.accepted, r.valid
  next : ∃ r, rows[report.accepted]? = some r ∧ ¬r.valid ∧
    step report.totals r = (report.totals, report.code)
  sums : Sums Plan.blank report.totals (fun w => ((rows.take report.accepted).map w).sum)
  bound : report.code ≤ 6

/-- With a remaining unit of capacity, even the most expensive valid
row must commit. Use the existing one-row batch postcondition here. -/
private theorem invalid {t : Totals} {r : Row} {left : Nat}
    (room : Headroom t (left+1)) (bad : (step t r).2 ≠ 0) : ¬r.valid := by
  intro good
  have fits : (shape 1).valid := by unfold shape Lengths.valid; decide
  have size : [r].length = (shape 1).kind.toNat := rfl
  obtain ⟨out, _, post, _⟩ := Linked.batch (shape 1) t [r] (fun _ => size)
  have needed : Headroom t ([r].length + left) := by
    rw [List.length_singleton, Nat.add_comm]; exact room
  have ok := (validBatch fits size post (by simpa only [List.mem_singleton, forall_eq] using good) needed).2.1
  have one := (post.shape.resolve_left (fun h => h.1 fits)).2
  have run := DeltaStream.extend one 0 []
  rw [if_pos ok, List.append_nil, observe, observe] at run
  simp only [if_neg bad] at run
  exact bad (congrArg Report.code run)

private theorem scan {rows done rest : List Row} {t : Totals}
    (length : rows.length < 2^64) (split : rows = done ++ rest)
    (accepted : Accepted step Plan.blank done t) (room : Headroom t rest.length)
    (bad : (observe t done.length rest).code ≠ 0) :
    Refusal rows (observe t done.length rest) := by
  induction rest generalizing done t with
  | nil => exact (bad rfl).elim
  | cons r tail ih =>
    rw [List.length_cons] at room
    rw [observe] at bad ⊢
    by_cases ok : (step t r).2 = 0
    · have commit : step t r = ((step t r).1, 0) := Prod.ext rfl ok
      rw [commit] at bad ⊢
      simp only [if_true] at bad ⊢
      have next := ih (done := done ++ [r]) (t := (step t r).1)
        (by simp [split]) (.snoc accepted commit) (roomRemaining room commit)
      rw [List.length_append, List.length_singleton] at next
      exact next bad
    · have inside : done.length < rows.length := by rw [split, List.length_append]; simp
      have small : (BitVec.ofNat 64 done.length).toNat = done.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have same : step t r = (t, (step t r).2) :=
        Prod.ext (stepLaw.unchanged t r ok) rfl
      rw [same]
      simp only [if_neg ok]
      have checked : Exact step Plan.blank rows
          ⟨t, BitVec.ofNat 64 done.length, (step t r).2⟩ :=
        ⟨done, r :: tail, split, small.symm, accepted, ok, stepLaw.bounded t r, same⟩
      have row : rows[done.length]? = some r := by
        rw [split, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        rfl
      exact ⟨inside, by simpa only [small] using checked.validRows,
        ⟨r, row, invalid room ok, same⟩, by simpa only [small] using checked.totals,
        stepLaw.bounded t r⟩

theorem refused {rows : List Row} (size : rows.length = 1000000)
    (bad : (observe Plan.blank 0 rows).code ≠ 0) :
    Refusal rows (observe Plan.blank 0 rows) := by
  have room : Headroom Plan.blank rows.length := by rw [size]; unfold Headroom; decide
  exact scan (done := []) (rest := rows) (by omega) rfl (.nil _) room bad

#print axioms flatten
#print axioms refused
end NiuePay.A64.Deferred.Prefix
