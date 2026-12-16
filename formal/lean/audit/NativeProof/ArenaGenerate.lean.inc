import ArenaRecord

/-!
Reconstruct the normalized address of every grant and every release
without using any captured addresses. The inputs are allocation
identities, request sizes and the order of the drops. A branch taken
for cleanup must release all blocks before the next prefix is checked.
-/
namespace NativeProof.ArenaGenerate
open Arena (Block Event)
open ArenaTrace (Action Groups plan exits)

def slot (i : Nat) := (i + 1) * 384

abbrev Occupied (live : List Block) (i : Nat) := ∃ b ∈ live, b.base = slot i

def choose (live : List Block) (i : Nat) : Nat → Option Nat
  | 0 => none
  | n + 1 => if Occupied live i then choose live (i+1) n else some i

theorem first {live : List Block} {i n j : Nat} (picked : choose live i n = some j) :
    i ≤ j ∧ j < i + n ∧ ¬Occupied live j ∧ ∀ k, i ≤ k → k < j → Occupied live k := by
  induction n generalizing i with
  | zero => simp [choose] at picked
  | succ n ih =>
    rw [choose] at picked
    split at picked
    · rename_i used
      obtain ⟨lo, hi, free, previous⟩ := ih picked
      refine ⟨by omega, by omega, free, ?_⟩
      intro k fromI lt
      by_cases h : k = i
      · exact h.symm ▸ used
      · exact previous k (by omega) lt
    · rename_i vacant
      cases Option.some.inj picked
      exact ⟨Nat.le_refl _, by omega, vacant, by intro k hk lt; omega⟩

theorem exhausted {live : List Block} {i n : Nat} :
    choose live i n = none ↔ ∀ j, i ≤ j → j < i+n → Occupied live j := by
  induction n generalizing i with
  | zero =>
    constructor
    · intro _ j lo hi; omega
    · intro _; rfl
  | succ n ih =>
    rw [choose]
    split
    · rename_i used
      rw [ih]
      constructor
      · intro tail j lo hi
        by_cases h : j = i
        · exact h.symm ▸ used
        · exact tail j (by omega) (by omega)
      · exact fun all j lo hi => all j (by omega) (by omega)
    · rename_i vacant
      exact ⟨fun h => by contradiction,
        fun full => (vacant (full i (Nat.le_refl _) (by omega))).elim⟩

def emit (live : List Block) : List Action → Option (List Block × List Event)
  | [] => some (live, [])
  | .grant id size :: xs => do
    guard (0 < size ∧ size ≤ 384)
    let i ← choose live 0 80
    let b : Block := ⟨id, slot i, size⟩
    let (after, es) ← emit (b :: live) xs
    return (after, .grant b :: es)
  | .free id :: xs => do
    let b ← live.find? (fun a => a.serial == id)
    let (after, es) ← emit (live.erase b) xs
    return (after, .free b :: es)

def destroy (live : List Block) (xs : List Action) : Option (List Event) := do
  let (after, es) ← emit live xs
  guard after.isEmpty
  return es

def generate (live : List Block) :
    List (List Action) → List (List Action) → Option (Groups × Groups)
  | [], [stop] => do return ([], [← destroy live stop])
  | call :: calls, stop :: stops => do
    let endHere ← destroy live stop
    let (next, log) ← emit live call
    let (later, results) ← generate next calls stops
    return (log :: later, endHere :: results)
  | _, _ => none

theorem reconstructed :
    generate [] plan exits = some (ArenaRecord.calls, ArenaRecord.cleanup) := by decide +kernel

theorem faults :
    emit [] [.grant 1 385] = none ∧
    emit [] [.grant 1 48, .free 1, .free 1] = none ∧
    destroy [] [.grant 1 1] = none ∧
    generate [] [[]] [[]] = none ∧
    emit [] [.grant 1 48, .free 1, .grant 2 1] =
      some ([⟨2, 384, 1⟩], [.grant ⟨1, 384, 48⟩, .free ⟨1, 384, 48⟩, .grant ⟨2, 384, 1⟩]) := by
  decide +kernel

run_cmd do
  checkNativeProofAxioms ``first
  checkNativeProofAxioms ``exhausted
  checkNativeProofAxioms ``reconstructed
  checkNativeProofAxioms ``faults

end NativeProof.ArenaGenerate
