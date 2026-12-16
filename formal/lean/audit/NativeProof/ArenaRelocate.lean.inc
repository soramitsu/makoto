import ArenaBytes

/-!
Translate every event by the same nonnegative offset. The allocator
can reuse an address after release. Translation preserves the serial,
the size and the complete live list, including the order of erasures.
-/
namespace NativeProof.ArenaRelocate
open Arena (Block Event State Valid Apart)

def move (delta : Nat) (b : Block) : Block := { b with base := b.base + delta }

def shift (delta : Nat) : Event → Event
  | .grant b => .grant (move delta b)
  | .free b => .free (move delta b)

def shifted (delta : Nat) (s : State) : State := ⟨s.high, s.live.map (move delta)⟩

def limit : Event → Nat
  | .grant b | .free b => b.base + b.size

-- The normalized slab starts at 384 and has 80 slots of 384 bytes.
abbrev fits (es : List Event) : Prop := ∀ e ∈ es, limit e ≤ 31104

private theorem injective {delta : Nat} {a b : Block} (eq : move delta a = move delta b) :
    a = b := by
  cases a
  cases b
  simpa [move] using eq

private theorem erase (delta : Nat) (live : List Block) (b : Block) :
    (live.map (move delta)).erase (move delta b) = (live.erase b).map (move delta) := by
  induction live with
  | nil => rfl
  | cons a as ih =>
    by_cases eq : a = b
    · subst a
      simp
    · have ne : move delta a ≠ move delta b := fun h => eq (injective h)
      rw [List.map_cons, List.erase_cons_tail (by simpa using ne),
        List.erase_cons_tail (by simpa using eq), List.map_cons, ih]

variable {s t : State} {es : List Event}

private theorem one {e : Event} (ok : Arena.step s e = some t)
    (delta : Nat) (aligned : delta % 8 = 0) (bound : limit e + delta ≤ 2^64) :
    Arena.step (shifted delta s) (shift delta e) = some (shifted delta t) := by
  cases e with
  | free b =>
    simp only [Arena.step] at ok
    split at ok
    · rename_i mem
      cases Option.some.inj ok
      have found : move delta b ∈ s.live.map (move delta) := List.mem_map_of_mem mem
      simp only [shift, Arena.step, shifted, if_pos found, erase]
    · contradiction
  | grant b =>
    simp only [Arena.step] at ok
    split at ok
    · rename_i test
      obtain ⟨fresh, valid, away⟩ := test
      cases Option.some.inj ok
      have check : Valid (move delta b) := by
        change b.base + b.size + delta ≤ 2^64 at bound
        unfold Valid at valid ⊢
        simp only [move]
        omega
      have apart : ∀ a ∈ s.live.map (move delta), Apart (move delta b) a := by
        intro a ha
        obtain ⟨old, mem, rfl⟩ := List.mem_map.mp ha
        have disjoint := away old mem
        unfold Apart at disjoint ⊢
        simp only [move]
        omega
      rw [shift, Arena.step, if_pos ⟨fresh, check, apart⟩]
      rfl
    · contradiction

theorem relocate (ok : Arena.run s es = some t)
    (delta : Nat) (aligned : delta % 8 = 0) (bounds : ∀ e ∈ es, limit e + delta ≤ 2^64) :
    Arena.run (shifted delta s) (es.map (shift delta)) = some (shifted delta t) := by
  induction es generalizing s with
  | nil => cases Option.some.inj ok; rfl
  | cons e es ih =>
    rw [Arena.run, Option.bind_eq_some_iff] at ok
    obtain ⟨mid, first, tail⟩ := ok
    rw [List.map_cons, Arena.run, one first delta aligned (bounds e (List.mem_cons_self ..)),
      Option.bind_some]
    exact ih tail (fun x hx => bounds x (List.mem_cons_of_mem _ hx))

theorem closed {n : Nat} (ok : Arena.run Arena.empty es = some ⟨n, []⟩)
    (fit : fits es) (delta : Nat) (aligned : delta % 8 = 0) (bound : delta + 31104 ≤ 2^64) :
    Arena.run Arena.empty (es.map (shift delta)) = some ⟨n, []⟩ := by
  apply relocate ok delta aligned
  intro e he
  have endBound := fit e he
  omega

theorem bytes {n : Nat} (ok : Arena.run Arena.empty es = some ⟨n, []⟩)
    (fit : fits es) (delta : Nat) (aligned : delta % 8 = 0) (bound : delta + 31104 ≤ 2^64) :
    ArenaBytes.allowed ArenaBytes.blank (es.map (shift delta)) ∧
    (es.map (shift delta)).foldl ArenaBytes.applyEvent ArenaBytes.blank = ArenaBytes.blank :=
  ArenaBytes.closed (closed ok fit delta aligned bound)

-- The final aligned slot may end exactly at 2^64. An unaligned shift
-- or one more word past the boundary must fail.
private def lastSlot : List Event :=
  [.grant ⟨1, 30720, 384⟩, .free ⟨1, 30720, 384⟩]

theorem boundaries :
    fits lastSlot ∧ Arena.run Arena.empty lastSlot = some ⟨1, []⟩ ∧
    Arena.run Arena.empty (lastSlot.map (shift (2^64 - 31104))) = some ⟨1, []⟩ ∧
    Arena.run Arena.empty (lastSlot.map (shift 1)) = none ∧
    Arena.run Arena.empty (lastSlot.map (shift (2^64 - 31104 + 8))) = none := by decide +kernel

run_cmd do
  checkNativeProofAxioms ``relocate
  checkNativeProofAxioms ``closed
  checkNativeProofAxioms ``bytes
  checkNativeProofAxioms ``boundaries

end NativeProof.ArenaRelocate
