import TableHeap
import StoreC

/-!
The names of bucket allocations are local to the proof. On each call
offer a name larger than every live name, advancing the counter even
if the allocator was never consulted. This supplies the freshness
premise for any finite input, including retries after refusals.
-/
namespace NativeProof.TableHistory
open GrowHeap (Heap live)
open TableArena (Blocks Covers)
open BucketLayout (Descriptor pair)
open HistoryTable
open TableReplay (Input Report)
open TableHeap (Data Encodes)

abbrev Supply := Nat → Input → Data

def Bounded (h : Heap) (next : Nat) := ∀ p, next ≤ p → h p = none

def Outside (h : Heap) (bs : Blocks) (p : Nat) :=
  h p ≠ none ∧ ∀ i, live (bs i) ≠ some p

def Protects (h : Heap) (bs : Blocks) (after : Heap) (blocks : Blocks) :=
  ∀ p, Outside h bs p → after p = h p ∧ Outside after blocks p

-- A live block independent of the table before the call remains
-- independent afterwards. Conversely, no buffer can be abandoned by
-- the table and appear among unrelated live allocations.
def Preserved (h : Heap) (bs : Blocks) (after : Heap) (blocks : Blocks) :=
  Protects h bs after blocks ∧ Protects after blocks h bs

private theorem trans {h mid last : Heap} {bs new blocks : Blocks}
    (a : Protects h bs mid new) (b : Protects mid new last blocks) : Protects h bs last blocks := by
  intro p hp
  obtain ⟨first, next⟩ := a p hp
  obtain ⟨second, final⟩ := b p next
  exact ⟨second.trans first, final⟩

def answer (n : Nat) (x : Input) : Option Nat := if x.failAt = 1 then none else some n

private theorem denial (n : Nat) (x : Input) :
    (answer n x).isNone = decide (x.failAt = 1) := by
  by_cases eq : x.failAt = 1 <;> simp [answer, eq]

def run (supply : Supply) (n : Nat) (h : Heap) (bs : Blocks) (t : TableState) :
    List Input → Option (Heap × Blocks × TableState × List Report)
  | [] => some (h, bs, t, [])
  | x :: xs => do
    let r ← TableC.invoke t x.key x.value (answer n x).isNone
    let (after, blocks) ← TableHeap.step h bs t x.key x.value (supply n x) (answer n x)
    let (last, finalBlocks, finalTable, reports) ← run supply (n+1) after blocks r.state xs
    return (last, finalBlocks, finalTable, TableReplay.capture r :: reports)

private theorem retains (h after : Heap) (bs blocks : Blocks) (i : Fin 4) (a : Option Nat)
    (safe : TableArena.Stable h (bs i) after (blocks i) a)
    (other : ∀ j, j ≠ i → blocks j = bs j) : Preserved h bs after blocks := by
  constructor
  · intro p hp
    obtain ⟨same, distinct⟩ := safe.1 p (hp.2 i) (Or.inl hp.1)
    refine ⟨same, same.symm ▸ hp.1, ?_⟩
    intro j
    by_cases eq : j = i
    · exact eq.symm ▸ distinct
    · rw [other j eq]
      exact hp.2 j
  · intro p hp
    obtain ⟨same, distinct⟩ := safe.2 p (hp.2 i) hp.1
    refine ⟨same.symm, same ▸ hp.1, ?_⟩
    intro j
    by_cases eq : j = i
    · exact eq.symm ▸ distinct
    · rw [← other j eq]
      exact hp.2 j

theorem sequence (repr : Descriptor) (supply : Supply) (xs : List Input)
    (keys : ∀ x ∈ xs, keyOK x.key)
    (encoded : ∀ n, ∀ x ∈ xs, Encodes repr x.key x.value (supply n x))
    (n : Nat) (h : Heap) (bs : Blocks) (t : TableState)
    (bound : Bounded h n) (sound : Sound t) (before : Covers (pair repr) h bs t) :
    ∃ last blocks finalTable reports,
      run supply n h bs t xs = some (last, blocks, finalTable, reports) ∧
      TableC.run t xs = some reports ∧ Sound finalTable ∧
      Covers (pair repr) last blocks finalTable ∧ Bounded last (n + xs.length) ∧
      Preserved h bs last blocks := by
  induction xs generalizing n h bs t with
  | nil =>
    exact ⟨h, bs, t, [], rfl, rfl, sound, before, bound, fun _ hp => ⟨rfl, hp⟩, fun _ hp => ⟨rfl, hp⟩⟩
  | cons x xs ih =>
    have key := keys x (List.mem_cons_self ..)
    have data := encoded n x (List.mem_cons_self ..)
    have fresh : ∀ q, answer n x = some q → h q = none := by
      intro q eq
      unfold answer at eq
      split at eq
      · contradiction
      · cases Option.some.inj eq
        exact bound _ (Nat.le_refl _)
    obtain ⟨r, updated, ok⟩ := update_sound t x.key x.value (answer n x).isNone sound key
    have ran := (TableC.agrees _ _ _ _ sound key).trans updated
    obtain ⟨mid, new, wrote, view, safe, other, _⟩ :=
      TableHeap.mutation repr t h bs x.key x.value _ _ r sound key data before fresh ran
    have next : Bounded mid (n+1) := by
      intro p later
      have unused := bound p (by omega)
      have distinct : answer n x ≠ some p := by
        have ne : n ≠ p := by omega
        unfold answer
        split <;> simp [ne]
      have empty : live (bs (SearchRead.bucket x.key)) ≠ some p := by
        intro liveHere
        rw [TableArena.in_heap before liveHere] at unused
        contradiction
      exact (safe.1 p empty (Or.inr distinct)).1.trans unused
    have stable : Sound r.state := by
      unfold Outcome at ok
      cases rep : r.reply with
      | ok old =>
        rw [rep] at ok
        exact ok.1
      | error =>
        rw [rep] at ok
        change r.state = t at ok
        rw [ok]
        exact sound
    obtain ⟨last, blocks, finalTable, reports, result, observed, good, covers, bounded, kept⟩ :=
      ih (fun y hy => keys _ (List.mem_cons_of_mem _ hy))
        (fun m y hy => encoded m _ (List.mem_cons_of_mem _ hy)) (n+1) mid new r.state next stable view
    refine ⟨last, blocks, finalTable, TableReplay.capture r :: reports, ?_, ?_, good, covers, ?_, ?_⟩
    · simp only [run, ran, Option.bind_eq_bind, Option.bind_some, wrote, result]
      rfl
    · rw [denial] at ran
      simp [TableC.run, ran, observed]
    · rw [List.length_cons, show n + (xs.length + 1) = n + 1 + xs.length by omega]
      exact bounded
    · have first := retains _ _ _ _ _ _ safe other
      exact ⟨trans first.1 kept.1, trans kept.2 first.2⟩

def execute (supply : Supply) (n : Nat) (h : Heap) (xs : List Input) :=
  FreshC.table.bind (fun t => run supply n h TableArena.empty t xs)

theorem from_empty (repr : Descriptor) (supply : Supply) (xs : List Input)
    (keys : ∀ x ∈ xs, keyOK x.key)
    (encoded : ∀ n, ∀ x ∈ xs, Encodes repr x.key x.value (supply n x))
    (n : Nat) (h : Heap) (bound : Bounded h n) :
    ∃ last blocks finalTable reports,
      execute supply n h xs = some (last, blocks, finalTable, reports) ∧
      TableReplay.replay initial xs = some reports ∧ Sound finalTable ∧
      Covers (pair repr) last blocks finalTable ∧
      (∀ p, h p ≠ none → last p = h p ∧ ∀ i, live (blocks i) ≠ some p) ∧
      (∀ p, last p ≠ none ↔ h p ≠ none ∨ ∃ i, live (blocks i) = some p) := by
  obtain ⟨last, blocks, finalTable, reports, done, same, good, covers, _, kept⟩ :=
    sequence repr supply xs keys encoded n h _ _ bound initial_sound (TableArena.initial _ _)
  refine ⟨last, blocks, finalTable, reports, ?_, ?_, good, covers, ?_, ?_⟩
  · rw [execute, FreshC.table_eq]
    exact done
  · rw [← TableC.histories initial xs initial_sound keys, same]
  · intro p hp
    obtain ⟨eq, _, free⟩ := kept.1 p ⟨hp, by simp [TableArena.empty, live]⟩
    exact ⟨eq, free⟩
  · intro p
    constructor
    · intro used
      by_cases inside : ∃ i, live (blocks i) = some p
      · exact .inr inside
      · exact .inl (kept.2 p ⟨used, fun i hit => inside ⟨i, hit⟩⟩).2.1
    · rintro (old | ⟨i, belongs⟩)
      · exact (kept.1 p ⟨old, by simp [TableArena.empty, live]⟩).2.1
      · rw [TableArena.in_heap covers belongs]
        simp

theorem observed (repr : Descriptor) (supply : Supply)
    (encoded : ∀ n, ∀ x ∈ TableReplay.inputs, Encodes repr x.key x.value (supply n x)) :
    ∃ last blocks finalTable,
      execute supply 0 (fun _ => none) TableReplay.inputs =
        some (last, blocks, finalTable, TableReplay.reports) ∧
      Covers (pair repr) last blocks finalTable ∧
      (∀ p, last p ≠ none ↔ ∃ i, live (blocks i) = some p) := by
  obtain ⟨last, blocks, finalTable, reports, done, replayed, _, covers, _, accounted⟩ :=
    from_empty repr supply TableReplay.inputs (by unfold keyOK; decide +kernel) encoded
      0 (fun _ => none) (fun _ _ => rfl)
  have eq := Option.some.inj (replayed.symm.trans TableReplay.confirmed)
  refine ⟨last, blocks, finalTable, eq ▸ done, covers, ?_⟩
  simpa using accounted

run_cmd do
  checkNativeProofAxioms ``sequence
  checkNativeProofAxioms ``from_empty
  checkNativeProofAxioms ``observed

end NativeProof.TableHistory
