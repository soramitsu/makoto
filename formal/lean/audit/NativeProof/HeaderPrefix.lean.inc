import HeaderMerge
import HeaderTrace

/-!
The inline table and initialized bucket cells share a single byte map.
At each prefix, including between the capacity and pointer assignments,
the table bytes account for exactly the stores so far. A represented
pointer word need not denote a live buffer at an intermediate prefix.
-/
namespace NativeProof.HeaderPrefix
open TransferBytes (Memory)
open HeaderWords (Value Represents)
open HeaderTrace (Capture Matches)
open HeaderDisjoint (overlay EventSafe TransferSafe)
open HeaderMerge (Step actions writes Safe inject schedule stamps execute inputs batch)
open Arena (Event)
open TransferRange (Sample)

variable {table : Nat} {hdr heap : Memory} {vs : List Value} {c : Capture}
  {es : List Event} {data : List Sample} {e : HeaderPlan.Edit} {k : Nat} {f : PlainTrace.Frame}

theorem carries (heap : Memory) (state : Represents hdr table vs) :
    Represents (overlay table hdr heap) table vs := by
  refine ⟨state.1, ?_⟩
  intro i v hit
  obtain ⟨fits, known⟩ := state.2 i v hit
  refine ⟨fits, ?_⟩
  intro j inside
  have bound := (List.getElem?_eq_some_iff.mp hit).1
  rw [state.1] at bound
  have width : (TableABI.pack v.ptr v.len v.cap).length = 24 := by rfl
  rw [width] at inside
  rw [HeaderDisjoint.inside hdr heap (by omega) (by omega)]
  exact known j (by rwa [width])

theorem append (a b : List Step) :
    actions (a ++ b) = actions a ++ actions b ∧
    writes (a ++ b) = writes a ++ writes b := by
  induction a with
  | nil => simp [actions, writes]
  | cons op a ih => cases op <;> simp [actions, writes, ih.1, ih.2]

def AtEvery (table : Nat) (m : Memory) (c : Capture) (steps : List Step) : Prop :=
  ∀ pre post, steps = pre ++ post →
    ∃ vs, HeaderWords.replay table c.before (writes pre) = some vs ∧
      HeaderWords.replay table vs (writes post) = some c.after ∧
      Represents (pre.foldl execute m) table vs

theorem every {steps : List Step} (before : Represents hdr table c.before)
    (accepted : HeaderWords.replay table c.before (writes steps) = some c.after)
    (safe : ∀ a ∈ actions steps, Safe table a)
    (bounded : ∀ w ∈ writes steps, table ≤ w.1 ∧ w.1+8 ≤ table+96) :
    AtEvery table (overlay table hdr heap) c steps := by
  intro pre post parts
  rw [parts, (append pre post).2] at accepted bounded
  rw [parts, (append pre post).1] at safe
  obtain ⟨vs, run, rest, seen, _⟩ := HeaderWords.prefixReplay before accepted
  refine ⟨vs, run, rest, ?_⟩
  rw [HeaderMerge.split hdr heap (fun _ h => safe _ (List.mem_append_left _ h))
    (fun _ h => bounded _ (List.mem_append_left _ h))]
  exact carries _ seen

def Row (table : Nat) (m : Memory) (es : List Event) (data : List Sample) (c : Capture) : Prop :=
  let steps := inject c.items (schedule 0 es data)
  Represents m table c.before ∧ stamps 0 steps = c.items ∧
    inputs m steps ∧ AtEvery table m c steps ∧
    Represents (batch m es data c.items) table c.after

theorem one (row : Matches table e k es f data c)
    (before : Represents hdr table c.before)
    (events : ∀ a ∈ es, EventSafe table a) (moves : ∀ a ∈ data, TransferSafe table a)
    (reads : TransferPhysical.reads heap 0 es data) :
    Row table (overlay table hdr heap) es data c ∧
    batch (overlay table hdr heap) es data c.items =
      overlay table (HeaderWords.run hdr c.words) (TransferPhysical.batch heap 0 es data) ∧
    Represents (HeaderWords.run hdr c.words) table c.after := by
  obtain ⟨sorted, bounds⟩ := HeaderTrace.order row
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, accepted⟩ := row
  have bounded := fun w h => (bounds w h).2
  have same := HeaderMerge.one hdr heap events moves bounded
  have after := (HeaderWords.simulate before accepted).1
  have ordered : HeaderMerge.Ordered (es.length + data.length) c.items :=
    ⟨sorted, fun w h => (bounds w h).1⟩
  have proj := HeaderMerge.projections c.items (schedule 0 es data)
  refine ⟨⟨carries heap before, HeaderMerge.chronology ordered,
    (HeaderMerge.reads hdr heap events moves bounded).mpr reads, ?_, ?_⟩, same, after⟩
  · apply every before
    · rw [proj.2]; exact accepted
    · rw [proj.1]; exact HeaderMerge.safe 0 events moves
    · rw [proj.2]
      intro w inside
      obtain ⟨item, h, rfl⟩ := List.mem_map.mp inside
      exact bounded item h
  · rw [same]
    exact carries _ after

run_cmd do
  checkNativeProofAxioms ``carries
  checkNativeProofAxioms ``append
  checkNativeProofAxioms ``every
  checkNativeProofAxioms ``one

end NativeProof.HeaderPrefix
