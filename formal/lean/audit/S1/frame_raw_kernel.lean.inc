
/-- These are the four functions in the pinned kernel. A different
    ordering or a changed body must be reviewed before regenerating. -/
theorem table : Checked actualTyped actualSignatures := by
  intro id f found
  rcases id with _|_|_|_|_|_|_|_|_|i <;> cases found
  · exact ⟨rfl,checkedTypes5⟩
  · exact ⟨rfl,checkedTypes6⟩
  · exact ⟨rfl,checkedTypes7⟩
  · exact ⟨rfl,checkedTypes8⟩

theorem rejected :
    ¬ Checked (fun i => if i = 5 then some wrongTag else actualTyped i) actualSignatures := by
  intro h
  have typed := (h 5 wrongTag rfl).2
  rw [wrongTagRejected] at typed
  contradiction

variable {calls : Calls} {rows : List (List Coeff)} {ws : List Weight}

theorem acceptance : covered actualTyped typed8 calls ↔ Storage.covered actualTyped typed8 calls :=
  equivalent table checkedTypes8 abi8

theorem replay : covered actualTyped typed8 calls ↔ agreesAtBudget actualTyped typed8 calls :=
  bounded table checkedTypes8 abi8

theorem production (source : covered actualTyped typed8 calls) (ok : Host calls rows ws (.ok true)) :
    RuntimeVerdict.defaultCheck actualTyped 8 rows ws = some true :=
  Raw.production (id := 8) (aid := 5) (pid := 6) (gid := 7)
    table rfl abi8 (by rw [programErasure]; rfl) source ok

theorem sound (source : covered actualTyped typed8 calls) (xs : List Int)
    (width : ∀ row ∈ rows, row.length = xs.length + 1)
    (ok : Host calls rows ws (.ok true)) :
    ¬ (∀ row ∈ rows, 0 ≤ NativeProof.value (HostMatrix.sourceRow row) xs) :=
  Raw.sound (id := 8) (aid := 5) (pid := 6) (gid := 7)
    table rfl abi8 (by rw [programErasure]; rfl) (by rw [programErasure]; rfl)
      (by rw [programErasure]; rfl) (by rw [programErasure]; rfl) source xs width ok

run_cmd do
  checkNativeProofAxioms ``table
  checkNativeProofAxioms ``rejected
  checkNativeProofAxioms ``acceptance
  checkNativeProofAxioms ``replay
  checkNativeProofAxioms ``production
  checkNativeProofAxioms ``sound

end NativeProof.Frames.Raw.Pinned
