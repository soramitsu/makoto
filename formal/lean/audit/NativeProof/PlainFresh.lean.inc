import ProvenanceObserved
import ArenaRelocate

/-!
Give every allocation its own 384-byte slot, even if its predecessor
is already dead. Replay the same sequence of grants and frees. In
this layout a byte address identifies one lifetime throughout the
run, so a stale address cannot silently name the next occupant.
-/
namespace NativeProof.PlainFresh
open Arena (Block Event State Valid Apart Contains Good run step empty)
open ArenaBytes (allowed blank applyEvent)
open ArenaRelocate (shift)
open ProvenanceHistory (Retires)

def move (b : Block) : Block := { b with base := 384 * b.serial }

def place : Event → Event
  | .grant b => .grant (move b)
  | .free b => .free (move b)

def state (s : State) : State := ⟨s.high, s.live.map move⟩

def block : Event → Block
  | .grant b | .free b => b

abbrev Small (b : Block) := b.serial ≤ 80 ∧ b.size ≤ 384
abbrev Fits (es : List Event) := ∀ e ∈ es, Small (block e)

-- The property applies to any two lifetimes, regardless of whether
-- their live intervals intersect. The exclusive end is not a byte.
abbrev Placed (delta : Nat) (b : Block) :=
  b.base = 384 * b.serial + delta ∧ b.size ≤ 384

abbrev Layout (delta : Nat) (es : List Event) :=
  ∀ e ∈ es, Placed delta (block e)

variable {s t : State} {a b : Block} {es : List Event} {delta : Nat}

theorem separate (left : Placed delta a) (right : Placed delta b)
    (ne : a.serial ≠ b.serial) : Apart a b := by
  unfold Placed at left right
  unfold Apart
  omega

-- Decoding needs no lifetime metadata from the pointer itself.
-- Only bytes strictly inside the live interval carry this guarantee.
theorem decode {p : Nat} (fixed : Placed delta b) (inside : Contains b p) :
    (p - delta) / 384 = b.serial ∧ (p - delta) % 384 = p - b.base := by
  unfold Placed at fixed
  unfold Contains at inside
  omega

theorem identify {p : Nat} (left : Placed delta a) (right : Placed delta b)
    (ha : Contains a p) (hb : Contains b p) : a.serial = b.serial ∧ p - a.base = p - b.base := by
  by_cases same : a.serial = b.serial
  · have eq : a.base = b.base := by rw [left.1, right.1, same]
    rw [eq]
    exact ⟨same, rfl⟩
  · have away := separate left right same
    unfold Contains at ha hb
    unfold Apart at away
    omega

-- Changing bases is injective on the live list because its serials
-- are distinct. It need not be injective on arbitrary input blocks.
private theorem erase (bs : List Block)
    (unique : ∀ a ∈ bs, a ≠ b → a.serial ≠ b.serial) :
    (bs.map move).erase (move b) = (bs.erase b).map move := by
  induction bs with
  | nil => rfl
  | cons a as ih =>
    by_cases eq : a = b
    · subst a
      simp
    · have ne : move a ≠ move b :=
        fun h => unique _ (List.mem_cons_self ..) eq
          (show (move a).serial = (move b).serial from congrArg Block.serial h)
      rw [List.map_cons, List.erase_cons_tail (by simpa using ne),
        List.erase_cons_tail (by simpa using eq), List.map_cons]
      exact congrArg (List.cons _) (ih (fun x hx => unique x (List.mem_cons_of_mem _ hx)))

private theorem one {e : Event} (ok : Good s) (old : ∀ b ∈ s.live, Small b)
    (done : step s e = some t) (fit : Small (block e)) :
    step (state s) (place e) = some (state t) ∧ ∀ b ∈ t.live, Small b := by
  cases e with
  | free b =>
    simp only [step] at done
    split at done
    · rename_i mem
      cases Option.some.inj done
      have found : move b ∈ s.live.map move := List.mem_map_of_mem mem
      have unique := fun a ha ne => (ok.separate a ha b mem ne).1
      refine ⟨?_, fun a ha => old a (List.mem_of_mem_erase ha)⟩
      simp only [step, place, state, if_pos found, erase _ unique]
    · contradiction
  | grant b =>
    simp only [step] at done
    split at done
    · rename_i test
      obtain ⟨issued, valid, _⟩ := test
      cases Option.some.inj done
      change Small b at fit
      have checked : Valid (move b) := by
        unfold Small at fit
        unfold Valid at valid ⊢
        simp only [move]
        omega
      have away : ∀ a ∈ s.live.map move, Apart (move b) a := by
        intro a ha
        obtain ⟨q, mem, rfl⟩ := List.mem_map.mp ha
        have prior := (ok.checked q mem).2.2
        exact separate (delta := 0) ⟨rfl, fit.2⟩ ⟨rfl, (old q mem).2⟩
          (show b.serial ≠ q.serial by omega)
      refine ⟨?_, ?_⟩
      · rw [place, step, if_pos ⟨issued, checked, away⟩]
        rfl
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | mem
        · exact fit
        · exact old a mem
    · contradiction

private theorem replay (ok : Good s) (old : ∀ b ∈ s.live, Small b)
    (done : run s es = some t) (fit : Fits es) :
    run (state s) (es.map place) = some (state t) := by
  induction es generalizing s with
  | nil => cases Option.some.inj done; rfl
  | cons e es ih =>
    rw [run, Option.bind_eq_some_iff] at done
    obtain ⟨mid, first, rest⟩ := done
    obtain ⟨moved, small⟩ := one ok old first (fit _ (List.mem_cons_self ..))
    rw [List.map_cons, run, moved, Option.bind_some]
    exact ih (Arena.preserve ok first) small rest (fun x hx => fit _ (List.mem_cons_of_mem _ hx))

theorem transport (done : run empty es = some t) (fit : Fits es) :
    run empty (es.map place) = some (state t) :=
  replay Arena.initial (by simp [empty]) done fit

private theorem live (old : ∀ b ∈ s.live, Placed delta b)
    (done : run s es = some t) (fixed : Layout delta es) :
    ∀ b ∈ t.live, Placed delta b := by
  induction es generalizing s with
  | nil => cases Option.some.inj done; exact old
  | cons e es ih =>
    rw [run, Option.bind_eq_some_iff] at done
    obtain ⟨mid, first, rest⟩ := done
    apply ih _ rest (fun x hx => fixed _ (List.mem_cons_of_mem _ hx))
    have here := fixed e (List.mem_cons_self ..)
    cases e with
    | free b =>
      simp only [step] at first
      split at first
      · cases Option.some.inj first
        exact fun a ha => old a (List.mem_of_mem_erase ha)
      · contradiction
    | grant b =>
      simp only [step] at first
      split at first
      · cases Option.some.inj first
        intro a ha
        rcases List.mem_cons.mp ha with rfl | mem
        · exact here
        · exact old a mem
      · contradiction

-- An address-only observation after a free now suffices. For every
-- later prefix, each byte formerly occupied by that block is vacant.
def Fresh (es : List Event) : Prop :=
  ∀ (pre : List Event) (b : Block) (later post : List Event),
    es = pre ++ .free b :: (later ++ post) →
    ∀ p, Contains b p → (pre ++ .free b :: later).foldl applyEvent blank p = none

theorem retired (done : run empty es = some t) (fixed : Layout delta es) : Fresh es := by
  intro pre b later post eq p inside
  subst es
  have was : Placed delta b := fixed (.free b) (List.mem_append_right _ (List.mem_cons_self ..))
  rw [← List.cons_append, ← List.append_assoc] at done
  obtain ⟨mid, first, _⟩ := Arena.cut Arena.initial done
  have image := (ArenaBytes.simulate (h := blank) Arena.initial (by simp [ArenaBytes.Represents, blank, empty])
    first).2
  obtain ⟨before, _, ok, released⟩ := Arena.cut Arena.initial first
  rw [run, Option.bind_eq_some_iff] at released
  obtain ⟨after, freed, rest⟩ := released
  have gone := ArenaLifetime.permanent (ArenaLifetime.released ok freed) rest
  cases hit : (pre ++ .free b :: later).foldl applyEvent blank p with
  | none => rfl
  | some a =>
    obtain ⟨mem, occupied⟩ := (image p a).mp hit
    have atCut : Layout delta (pre ++ .free b :: later) := by
      intro e he
      apply fixed
      rw [List.mem_append] at he ⊢
      rcases he with left | right
      · exact Or.inl left
      · right
        rw [← List.cons_append]
        exact List.mem_append_left post right
    have now := live (by simp [empty]) first atCut a mem
    exact (gone.2 a mem (identify now was occupied inside).1).elim

-- One contract covers the normalized trace and the translation to
-- the actual slab. The upper bound is the exclusive end of slot 80.
private theorem placement (fit : Fits es) :
    Layout 0 (es.map place) ∧ ArenaRelocate.fits (es.map place) := by
  constructor
  · intro e he
    obtain ⟨src, mem, rfl⟩ := List.mem_map.mp he
    have small := fit _ mem
    cases src <;> exact ⟨rfl, small.2⟩
  · intro e he
    obtain ⟨src, mem, rfl⟩ := List.mem_map.mp he
    have small := fit _ mem
    cases src <;> simp only [Small, block, place, ArenaRelocate.limit, move] at small ⊢ <;> omega

abbrev Closed (es : List Event) (n : Nat) :=
  run empty es = some ⟨n, []⟩ ∧ Retires es ∧ Fresh es ∧
    allowed blank es ∧ es.foldl applyEvent blank = blank

private theorem finish {n : Nat} (done : run empty es = some ⟨n, []⟩)
    (fixed : Layout delta es) : Closed es n :=
  ⟨done, ProvenanceHistory.permanent done, retired done fixed, ArenaBytes.closed done⟩

theorem closed {n : Nat} (done : run empty es = some ⟨n, []⟩) (fit : Fits es) :
    Closed (es.map place) n :=
  finish (transport done fit) (placement fit).1

theorem rebase {n : Nat} (done : run empty es = some ⟨n, []⟩) (fit : Fits es)
    (delta : Nat) (aligned : delta % 8 = 0) (bound : delta + 31104 ≤ 2^64) :
    Closed ((es.map place).map (shift delta)) n := by
  obtain ⟨fixed, limits⟩ := placement fit
  have alignedRun := ArenaRelocate.closed (closed done fit).1 limits delta aligned bound
  apply finish (delta := delta) alignedRun
  intro e he
  obtain ⟨src, mem, rfl⟩ := List.mem_map.mp he
  have valid := fixed _ mem
  cases src <;> exact ⟨congrArg (· + delta) valid.1, valid.2⟩

def expected (k : Nat) := (ProvenanceObserved.expected k).map (List.map place)

private theorem bounded : Fits (ArenaRecord.calls.flatten ++ ArenaRecord.cleanup.flatten) := by
  decide +kernel

private theorem atStop {k : Nat} (observed : ProvenanceObserved.expected k = some es) :
    Fits es := by
  obtain ⟨stop, atIndex, rfl⟩ := Option.map_eq_some_iff.mp observed
  intro e mem
  apply bounded e
  rcases List.mem_append.mp mem with early | late
  · obtain ⟨group, inCalls, hit⟩ := List.mem_flatten.mp early
    exact List.mem_append_left _ (List.mem_flatten.mpr ⟨group, List.mem_of_mem_take inCalls, hit⟩)
  · exact List.mem_append_right _ (List.mem_flatten.mpr ⟨stop, List.mem_of_getElem? atIndex, late⟩)

theorem every (k : Nat) (le : k ≤ 35) :
    ∃ es high, expected k = some es ∧ Closed es high := by
  obtain ⟨es, high, _, ran, _, _, _, observed⟩ := ProvenanceObserved.generated k le
  exact ⟨_, high, by rw [expected, observed, Option.map_some], closed ran (atStop observed)⟩

theorem relocated (k : Nat) (le : k ≤ 35) (delta : Nat)
    (aligned : delta % 8 = 0) (bound : delta + 31104 ≤ 2^64) :
    ∃ es high, expected k = some es ∧ Closed (es.map (shift delta)) high := by
  obtain ⟨es, high, _, ran, _, _, _, observed⟩ := ProvenanceObserved.generated k le
  exact ⟨_, high, by rw [expected, observed, Option.map_some],
    rebase ran (atStop observed) delta aligned bound⟩

-- Observe bytes by address alone. At call 8 the original layout has
-- silently transferred the byte formerly occupied by key 9 to key 11.
-- In the fresh layout even the address alone distinguishes them.
private def retried := (ArenaRecord.calls.take 8).flatten
private def old := Block.mk 9 3072 1
private def newKey := Block.mk 11 3072 1

theorem retry :
    (retried.foldl applyEvent blank) old.base = some newKey ∧
    (retried.map place).foldl applyEvent blank (move old).base = none ∧
    (retried.map place).foldl applyEvent blank (move newKey).base = some (move newKey) ∧
    (move old).base = 3456 ∧ (move newKey).base = 4224 ∧
    PayloadFixture.bank 9 = some [97] ∧ PayloadFixture.bank 11 = some [97] := by
  decide +kernel

-- One extra byte makes slot 1 overlap slot 2. The input trace
-- itself is legal. The size premise is necessary for transport.
private def wide : List Event :=
  [.grant ⟨1, 384, 385⟩, .grant ⟨2, 1152, 1⟩, .free ⟨2, 1152, 1⟩, .free ⟨1, 384, 385⟩]

theorem overflow :
    ¬Fits wide ∧ run empty wide = some ⟨2, []⟩ ∧ run empty (wide.map place) = none := by
  decide +kernel

run_cmd do
  checkNativeProofAxioms ``separate
  checkNativeProofAxioms ``decode
  checkNativeProofAxioms ``identify
  checkNativeProofAxioms ``transport
  checkNativeProofAxioms ``retired
  checkNativeProofAxioms ``closed
  checkNativeProofAxioms ``rebase
  checkNativeProofAxioms ``every
  checkNativeProofAxioms ``relocated
  checkNativeProofAxioms ``retry
  checkNativeProofAxioms ``overflow

end NativeProof.PlainFresh
