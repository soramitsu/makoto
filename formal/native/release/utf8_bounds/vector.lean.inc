def prefixWords : List Nat := @0@
def entry (first last size : Nat) := Norito.Release.TextImports.validPrelude @1@ prefixWords first last size
theorem enters (first last size : Nat) : entry first last size = some (if first ≤ last ∧ last ≤ size ∧ first < last then @2@ else @3@) := by
  by_cases under : last < first <;> by_cases over : size < last <;> by_cases empty : last-first = 0
  all_goals first | omega | simp [entry,prefixWords,Norito.Release.TextImports.validPrelude,
    Norito.Release.TextImports.condTarget,Norito.Native.Flow.bits,Norito.Native.Flow.target,
    Norito.Native.Flow.signed,guard,under,over,empty] <;> omega
def entryCount (first last size : Nat) := if last < first ∨ size < last then last else last-first
theorem vectorOrScalarExit (first last size : Nat) (domain : first < 2^64 ∧ last < 2^64 ∧ size < 2^64) :
    ∃ pc, entry first last size = some pc ∧ Reaches decodedTable (@4@*(last-first)+@4@) pc (entryCount first last size) := by
  rw [enters,authenticated]
  split <;> rename_i h
  · refine ⟨_,rfl,exits table scale safe _ _ _ r@2@ rfl ?_ ?_ ?_⟩
    all_goals simp [r@2@,rank,scale,entryCount] <;> first | omega | split <;> omega
  · refine ⟨_,rfl,exits table scale safe _ _ _ r@3@ rfl ?_ ?_ ?_⟩
    all_goals simp [r@3@,rank,scale,entryCount] <;> first | omega | split <;> omega
theorem tailCount (n : Nat) (lo : r@5@.low ≤ n) (hi : n ≤ r@5@.high) : 1 ≤ n ∧ n ≤ 15 := ⟨lo,hi⟩
theorem tailABI (sp src len pos n : Nat) (frame : 128 ≤ sp ∧ sp < 2^64)
    (address : src+len < 2^64) (inside : pos+n ≤ len) (tail : n ≤ 15)
    (separate : src+len ≤ sp-128 ∨ sp ≤ src) :
    src+pos+n < 2^64 ∧ sp-32+n ≤ sp ∧ (src+pos+n ≤ sp-32 ∨ sp-32+n ≤ src+pos) := by omega
theorem scalarSetup : raw[137]! = 0x52800028 ∧ raw[138]! = 0x52800020 ∧
    decode raw @1@ @6@ @7@ @8@ = some (.next @7@) := by decide +kernel
theorem mutationDecoded : decode (raw.set! @9@ @10@) @1@ @6@ @7@ @11@ = some (.choose @11@ @12@) := by decide +kernel
theorem mutationSelf (n : Nat) (clobber : BitVec 64) : eval (.choose @11@ @12@) n true clobber = .next @11@ n := rfl
def mutatedTable (p : Nat) := if p=@11@ then some {r@11@ with op := .choose @11@ @12@} else table p
theorem mutatedDoesNotReturn (n fuel : Nat) : ¬ Reaches mutatedTable fuel @11@ n := by
  induction fuel with
  | zero => simp [Reaches]
  | succ k ih =>
    rintro ⟨r,h,step⟩
    simp [mutatedTable] at h; subst r
    exact ih (step true 0)
end Norito.Release.Utf8Progress
