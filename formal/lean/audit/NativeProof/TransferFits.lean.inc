import TransferImage

/-!
A field starts on a 24-byte boundary relative to the allocation that
contains all its bytes. Distinct allocations need only the arena's
alignment. Repeated writes can shadow a field at the same address,
but fields at different addresses cannot overlap even partially.
-/
namespace NativeProof.TransferFits
open Arena (State Event Block Good run step)
open TransferImage (Heap expire install)

abbrev Fits (s : State) (h : Heap) :=
  ∀ x ∈ h, ∃ b ∈ s.live, ∃ i : Nat, x.1 = b.base + i*24 ∧ i*24 + 24 ≤ b.size

variable {s t : State} {h : Heap} {es : List Event} {b : Block}
  {p i : Nat} {xs : List Nat}

theorem aligned (good : Good s) (ok : Fits s h) :
    ∀ x ∈ h, ∀ y ∈ h, x.1 = y.1 ∨ x.1 + 24 ≤ y.1 ∨ y.1 + 24 ≤ x.1 := by
  intro x hx y hy
  obtain ⟨a, ha, j, left, fits⟩ := ok x hx
  obtain ⟨c, hc, k, right, room⟩ := ok y hy
  by_cases same : a = c
  · subst c
    rcases Nat.lt_trichotomy j k with lt | eq | gt <;> omega
  · have apart := (good.separate _ ha _ hc same).2
    unfold Arena.Apart at apart
    omega

private theorem one {e : Event} (good : Good s) (ok : Fits s h)
    (done : step s e = some t) : Fits t (expire h e) := by
  cases e with
  | grant a =>
    simp only [step] at done
    split at done
    · cases Option.some.inj done
      intro x mem
      obtain ⟨c, active, atField⟩ := ok x mem
      exact ⟨c, List.mem_cons_of_mem _ active, atField⟩
    · contradiction
  | free a =>
    simp only [step] at done
    split at done
    · cases Option.some.inj done
      intro x mem
      simp only [expire, List.mem_filter, decide_eq_true_eq] at mem
      obtain ⟨c, active, j, addr, width⟩ := ok x mem.1
      have ne : c ≠ a := by
        intro eq
        subst c
        omega
      exact ⟨c, good.once.mem_erase_iff.mpr ⟨ne, active⟩, j, addr, width⟩
    · contradiction

theorem events (good : Good s) (ok : Fits s h) (ran : run s es = some t) :
    Fits t (es.foldl expire h) := by
  induction es generalizing s h with
  | nil => cases Option.some.inj ran; exact ok
  | cons e es ih =>
    rw [run, Option.bind_eq_some_iff] at ran
    obtain ⟨mid, first, tail⟩ := ran
    exact ih (Arena.preserve good first) (one good ok first) tail

theorem placed (ok : Fits s h) (live : b ∈ s.live) (addr : p = b.base + i*24)
    (fits : i*24 + xs.length*24 ≤ b.size) : Fits s (install h p xs) := by
  induction xs generalizing h p i with
  | nil => exact ok
  | cons x xs ih =>
    rw [List.length_cons] at fits
    have extended : Fits s ((p,x) :: h) := by
      intro y mem
      rcases List.mem_cons.mp mem with rfl | old
      · exact ⟨b, live, i, addr, by omega⟩
      · exact ok _ old
    exact ih (i := i+1) (p := p+24) extended (by omega) (by omega)

run_cmd do
  checkNativeProofAxioms ``aligned
  checkNativeProofAxioms ``events
  checkNativeProofAxioms ``placed

end NativeProof.TransferFits
