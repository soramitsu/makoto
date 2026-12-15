import PlainLayout

/-!
An owner surviving a sequence of grants and releases keeps its block
and its physical bytes. This lets the next table call reuse previously
translated entries while resolving its own arguments in the new arena.
The base map need not agree on expired or newly created owners.
-/
namespace NativeProof.PlainPreserve
open Arena (Block State Event Good run)
open PlainLayout (base heap Resident address resolve)
open PlainEdit (translate)
open PayloadPool (names)
open PayloadC (Raw owner)
open PayloadPredict (Chains)
open PayloadBalance (flatten)
open GrowHeap (Heap)

abbrev Keeps (es : List Event) (p : Nat) :=
  ∀ b : Block, Event.free b ∈ es → b.serial ≠ p

variable {s t : State} {b : Block} {p : Nat} {es : List Event} {bank : Heap}
  {d : Raw} {ds : List Raw} {cs : Chains}

theorem retains (ok : Good s) (ran : run s es = some t) (after : Resident t bank p) :
    Keeps es p := by
  intro old hit eq
  obtain ⟨pre, post, rfl⟩ := List.mem_iff_append.mp hit
  obtain ⟨mid, _, good, tail⟩ := Arena.cut ok ran
  rw [run, Option.bind_eq_some_iff] at tail
  obtain ⟨next, freed, rest⟩ := tail
  have gone := ArenaLifetime.permanent (ArenaLifetime.released good freed) rest
  obtain ⟨current, mem, id, _⟩ := after
  exact gone.2 _ mem (id.trans eq.symm)

theorem survives (ran : run s es = some t) (here : b ∈ s.live) (kept : Keeps es b.serial) :
    b ∈ t.live := by
  induction es generalizing s with
  | nil => cases Option.some.inj ran; exact here
  | cons e es ih =>
    rw [run, Option.bind_eq_some_iff] at ran
    obtain ⟨mid, first, rest⟩ := ran
    apply ih rest _ (fun a h => kept a (List.mem_cons_of_mem _ h))
    cases e with
    | grant a =>
      simp only [Arena.step] at first
      split at first
      · cases Option.some.inj first
        exact List.mem_cons_of_mem _ here
      · contradiction
    | free a =>
      simp only [Arena.step] at first
      split at first
      · cases Option.some.inj first
        have ne : b ≠ a := fun eq =>
          kept a (List.mem_cons_self ..) (congrArg Block.serial eq.symm)
        exact (List.mem_erase_of_ne ne).mpr here
      · contradiction

theorem resident (ok : Good s) (ran : run s es = some t) (before : Resident s bank p)
    (kept : Keeps es p) :
    Resident t bank p ∧ base s p = base t p ∧ heap s bank (base s p) = heap t bank (base s p) := by
  obtain ⟨a, mem, rfl, size⟩ := before
  have live := survives ran mem kept
  have valid := Arena.safe ok ran
  refine ⟨⟨a, live, rfl, size⟩, (address ok mem).trans (address valid live).symm, ?_⟩
  rw [address ok mem, resolve ok mem, resolve valid live]

theorem descriptor (ok : Good s) (ran : run s es = some t)
    (before : ∀ p, owner d = some p → Resident s bank p)
    (kept : ∀ p, owner d = some p → Keeps es p) :
    translate (base s) d = translate (base t) d := by
  unfold translate
  cases hit : owner d with
  | none => rfl
  | some p =>
    exact congrArg (fun q => TableABI.word 8 q ++ d.drop 8)
      (resident ok ran (before p hit) (kept p hit)).2.1

-- A retained descriptor can be read in the later heap as it stands.
-- Its bytes, including the original pointer word, need no rewriting.
theorem read {v : GetAllocation.Bytes} (ok : Good s) (ran : run s es = some t)
    (stored : TableABI.Stored bank v d)
    (before : ∀ p, owner d = some p → Resident s bank p)
    (kept : ∀ p, owner d = some p → Keeps es p) :
    TableABI.read (heap t bank) (translate (base s) d) = some v := by
  have after := fun p hit => (resident ok ran (before p hit) (kept p hit)).1
  rw [descriptor ok ran before kept]
  exact (TableABI.decodes (PlainLayout.translated (Arena.safe ok ran) stored after).1).1

theorem inventory (ok : Good s) (ran : run s es = some t)
    (before : ∀ p ∈ names ds, Resident s bank p)
    (kept : ∀ p ∈ names ds, Keeps es p) :
    ds.map (translate (base s)) = ds.map (translate (base t)) := by
  apply List.map_congr_left
  intro d mem
  have hit (p : Nat) (h : owner d = some p) : p ∈ names ds :=
    List.mem_filterMap.mpr ⟨d, mem, h⟩
  exact descriptor ok ran (fun p h => before p (hit p h)) (fun p h => kept p (hit p h))

theorem chains (ok : Good s) (ran : run s es = some t)
    (before : ∀ p ∈ names (flatten cs), Resident s bank p)
    (kept : ∀ p ∈ names (flatten cs), Keeps es p) :
    PlainEdit.chains (base s) cs = PlainEdit.chains (base t) cs := by
  funext i
  unfold PlainEdit.chains
  apply List.map_congr_left
  intro e mem
  have atBucket : i ∈ DropC.indices DropC.program :=
    (show ∀ j : Fin 4, j ∈ DropC.indices DropC.program by decide) i
  have field (d : Raw) (h : d ∈ [e.1, e.2]) :
      translate (base s) d = translate (base t) d := by
    have located : d ∈ flatten cs := List.mem_flatMap.mpr
      ⟨i, atBucket, List.mem_flatMap.mpr ⟨e, mem, h⟩⟩
    have hit (p : Nat) (same : owner d = some p) : p ∈ names (flatten cs) :=
      List.mem_filterMap.mpr ⟨d, located, same⟩
    exact descriptor ok ran (fun p h => before p (hit p h)) (fun p h => kept p (hit p h))
  exact Prod.ext (field e.1 (by simp)) (field e.2 (by simp))

run_cmd do
  checkNativeProofAxioms ``retains
  checkNativeProofAxioms ``survives
  checkNativeProofAxioms ``resident
  checkNativeProofAxioms ``descriptor
  checkNativeProofAxioms ``read
  checkNativeProofAxioms ``inventory
  checkNativeProofAxioms ``chains

end NativeProof.PlainPreserve
