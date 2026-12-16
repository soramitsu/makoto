import ProvenanceFresh
import ProvenanceSlab
import PayloadInterleave

/-!
From the empty table to its destructor, an admissible allocator need
only support the peak number of simultaneous owners and the maximum
request size. Supplies describes the allocator independently of any
table trace. In particular it does not constrain a free or its order.
-/
namespace NativeProof.ProvenanceHistory
open ProvenanceBook (Place Supplies fits emit)
open ProvenancePlan (compute schedule)
open PayloadInput (Ready pending)
open TableReplay (Input)
open TableHistory (Supply Bounded)
open GrowHeap (Heap)
open Arena (Event Block)

def realizes (bank : Heap) (supply : Supply) (n : Nat) (xs : List Input)
    (slots bound : Nat) (place : Place) : Option (List Event) := do
  let ops ← compute supply n xs
  guard (fits bank slots bound 0 ops)
  emit bank place 0 [] ops

def Retires (es : List Event) : Prop :=
  ∀ (pre : List Event) (b : Block) (later post : List Event),
    es = pre ++ .free b :: (later ++ post) →
    ∃ mid, Arena.run Arena.empty (pre ++ .free b :: later) = some mid ∧
      ∀ old : Block, old.serial = b.serial → Arena.step mid (.free old) = none ∧
        ∀ off size, ArenaLifetime.access mid old off size = none

theorem permanent {es : List Event} {final : Arena.State}
    (done : Arena.run Arena.empty es = some final) : Retires es := by
  intro pre b later post eq
  subst es
  obtain ⟨before, first, ok, rest⟩ := Arena.cut Arena.initial done
  change Arena.run before ((.free b :: later) ++ post) = some final at rest
  obtain ⟨mid, ran, _⟩ := Arena.cut ok rest
  exact ⟨mid, by rw [Arena.append, first, Option.bind_some, ran], ArenaLifetime.stale ok ran⟩

variable {bank : Heap} {supply : Supply} {n : Nat} {xs : List Input}
  {place : Place} {slots bound : Nat}

theorem complete (keys : ∀ x ∈ xs, HistoryTable.keyOK x.key)
    (ready : Ready bank supply n xs) (unique : (PayloadPool.names (pending supply n xs)).Nodup)
    (h : Heap) (bounded : Bounded h n) (allocator : Supplies slots bound place)
    (capacity : (compute supply n xs).any (fits bank slots bound 0) = true) :
    ∃ last steps reports drops ops es high,
      TableReplay.replay HistoryTable.initial xs = some reports ∧
      PayloadHistory.run supply n (PayloadCleanup.start h bank) xs =
        some (last, steps, PayloadHistory.replies reports) ∧
      DropC.run DropC.program last.blocks last.buckets = some (h, drops) ∧
      PayloadInterleave.run last.buckets last.pool drops =
        some (h, PayloadCleanup.cleared bank (pending supply n xs)) ∧
      schedule supply n xs reports = some ops ∧
      (ProvenanceFresh.issued ops).Nodup ∧
      emit bank place 0 [] ops = some es ∧
      realizes bank supply n xs slots bound place = some es ∧
      Arena.run Arena.empty es = some ⟨high, []⟩ ∧ Retires es ∧
      ArenaBytes.allowed ArenaBytes.blank es ∧
      es.foldl ArenaBytes.applyEvent ArenaBytes.blank = ArenaBytes.blank := by
  obtain ⟨ops, built, order, sizes⟩ := ProvenancePlan.from_empty keys ready unique h bounded
  have fresh := ProvenanceFresh.fresh built order unique
  obtain ⟨last, steps, reports, ran, replay, _, closed, _⟩ :=
    PayloadCleanup.from_empty bank supply xs keys n h bounded ready unique
  obtain ⟨drops, destroyed, _, returned⟩ := PayloadInterleave.ordered closed
  rw [built] at capacity
  change fits bank slots bound 0 ops = true at capacity
  obtain ⟨es, high, emitted, accepted, bytes⟩ :=
    ProvenanceBook.generate allocator order sizes capacity
  refine ⟨last, steps, reports, drops, ops, es, high, replay, ran, destroyed, returned,
    ?_, fresh, emitted, ?_, accepted, permanent accepted, bytes⟩
  · rwa [compute, replay, Option.bind_some] at built
  · simp [realizes, built, guard, capacity, emitted]

-- Exhaustion rejects the projected history before physical replay.
theorem exhausted (absent : (compute supply n xs).any (fits bank slots bound 0) = false) :
    realizes bank supply n xs slots bound place = none := by
  cases planned : compute supply n xs with
  | none => simp [realizes, planned]
  | some ops =>
    rw [planned] at absent
    change fits bank slots bound 0 ops = false at absent
    simp [realizes, planned, guard, absent]

run_cmd do
  checkNativeProofAxioms ``permanent
  checkNativeProofAxioms ``complete
  checkNativeProofAxioms ``exhausted

end NativeProof.ProvenanceHistory
