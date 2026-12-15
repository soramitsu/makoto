import ArenaBytes

/-!
An old lifetime cannot be revived. Byte addresses can repeat but an
access or release must use the current allocation's entire identity.
The serial is proof metadata. The implementation stores a raw pointer.
-/
namespace NativeProof.ArenaLifetime
open Arena (Block Event State Good Valid Contains Apart step run empty)
open ArenaBytes (Heap Represents)

def Retired (s : State) (serial : Nat) :=
  serial ≤ s.high ∧ ∀ b ∈ s.live, b.serial ≠ serial

-- A nonempty request at an offset must fit without arithmetic wrap.
def access (s : State) (b : Block) (off width : Nat) : Option Nat :=
  if b ∈ s.live ∧ 0 < width ∧ off + width ≤ b.size then some (b.base + off) else none

variable {s t : State} {b : Block} {es : List Event}

theorem bytes {off width base : Nat} {h : Heap} (ok : Good s) (image : Represents h s)
    (read : access s b off width = some base) :
    0 < width ∧ 0 < base ∧ base + width ≤ 2^64 ∧
    ∀ j, j < width → h (base + j) = some b ∧
      ∀ a ∈ s.live, Contains a (base + j) → a = b := by
  simp only [access] at read
  split at read
  · rename_i check
    obtain ⟨live, positive, fits⟩ := check
    cases Option.some.inj read
    have valid := (ok.checked b live).1
    unfold Valid at valid
    refine ⟨positive, by omega, by omega, ?_⟩
    intro j lt
    have inside : Contains b (b.base + off + j) := by unfold Contains; omega
    exact ⟨(image _ _).mpr ⟨live, inside⟩, fun a mem hit => Arena.unique ok mem live hit inside⟩
  · contradiction

theorem released (ok : Good s) (done : step s (.free b) = some t) :
    Retired t b.serial := by
  simp only [step] at done
  split at done
  · rename_i mem
    cases Option.some.inj done
    refine ⟨(ok.checked b mem).2.2, ?_⟩
    intro a active
    obtain ⟨different, prior⟩ := ok.once.mem_erase_iff.mp active
    exact (ok.separate a prior b mem different).1
  · contradiction

private theorem next {n : Nat} {e : Event} (gone : Retired s n) (done : step s e = some t) :
    Retired t n := by
  obtain ⟨issued, absent⟩ := gone
  cases e with
  | free a =>
    simp only [step] at done
    split at done
    · cases Option.some.inj done
      exact ⟨issued, fun q hq => absent q (List.mem_of_mem_erase hq)⟩
    · contradiction
  | grant a =>
    simp only [step] at done
    split at done
    · rename_i test
      have fresh := test.1
      cases Option.some.inj done
      refine ⟨show n ≤ a.serial by omega, ?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | old
      · omega
      · exact absent q old
    · contradiction

theorem permanent {n : Nat} (gone : Retired s n) (done : run s es = some t) :
    Retired t n := by
  induction es generalizing s with
  | nil => cases Option.some.inj done; exact gone
  | cons e es ih =>
    rw [run, Option.bind_eq_some_iff] at done
    obtain ⟨mid, first, rest⟩ := done
    exact ih (next gone first) rest

theorem stale (ok : Good s) (done : run s (.free b :: es) = some t) :
    ∀ old : Block, old.serial = b.serial →
      step t (.free old) = none ∧ ∀ off width, access t old off width = none := by
  rw [run, Option.bind_eq_some_iff] at done
  obtain ⟨mid, first, rest⟩ := done
  have gone := permanent (released ok first) rest
  intro old eq
  have missing : old ∉ t.live := fun present => gone.2 old present eq
  simp [step, access, missing]

-- Adjacent intervals are legal. Overlaps and releases of a subrange
-- are forbidden even when their base addresses are aligned.
private def large := Block.mk 1 8 48
private def small := Block.mk 2 8 1

theorem controls :
    run empty [.grant large, .grant ⟨2, 56, 8⟩] = some ⟨2, [⟨2, 56, 8⟩, large]⟩ ∧
    run empty [.grant large, .grant ⟨2, 48, 32⟩] = none ∧
    run empty [.grant large, .free ⟨1, 16, 40⟩] = none ∧
    run empty [.grant large, .free ⟨1, 8, 47⟩] = none ∧
    run empty [.grant large, .free large, .grant large] = none ∧
    run empty [.grant large, .free large, .grant small] = some ⟨2, [small]⟩ ∧
    access ⟨2, [small]⟩ large 0 1 = none ∧ access ⟨2, [small]⟩ small 0 1 = some 8 ∧
    access ⟨2, [small]⟩ small 0 2 = none ∧
    step empty (.grant ⟨1, 2^64 - 8, 8⟩) = some ⟨1, [⟨1, 2^64 - 8, 8⟩]⟩ ∧
    step empty (.grant ⟨1, 2^64 - 8, 9⟩) = none ∧
    step empty (.grant ⟨1, 7, 1⟩) = none ∧
    step empty (.grant ⟨1, 0, 1⟩) = none ∧
    step empty (.grant ⟨1, 8, 0⟩) = none := by decide +kernel

run_cmd do
  checkNativeProofAxioms ``bytes
  checkNativeProofAxioms ``released
  checkNativeProofAxioms ``permanent
  checkNativeProofAxioms ``stale
  checkNativeProofAxioms ``controls

end NativeProof.ArenaLifetime
