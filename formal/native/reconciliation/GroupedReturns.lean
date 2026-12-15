import GroupedLedger

/-!
Recover the actual last edge of a returning batch and its reached loop
state. Lift an observation about a single return to each call in the
million-row execution, preserving the caller's exact memory between calls.
-/
namespace NiuePay.A64.Grouped
open NiuePay.Batch ColumnMemory RecordMemory
set_option maxRecDepth 8192
set_option maxHeartbeats 250000

abbrev Reader := Room.Reader

variable {n : Lengths} {caller : Totals} {read : Reader} {out : Outcome Totals}

attribute [local irreducible] entry iteration fromMemory

/-- A returning path either ends at entry or reaches a particular live head
and reads the row at that index. The reader is the same on the entire path. -/
theorem lastEdge (run : (machine n caller read).returns .entry out) :
    entry n caller = some (.done out) ∨
    ∃ fast i t r, (machine n caller read).path .entry (.head fast i t) ∧
      read i t = some r ∧ iteration fast n i t r = some (.ret out) := by
  rw [sameMachine] at run
  rcases Room.lastEdge run with direct | ⟨fast, i, t, r, reached, got, done⟩
  · left
    rw [Room.selector] at direct
    rw [selector]
    split <;> rename_i shape
    · rw [if_pos shape] at direct
      split <;> rename_i empty
      · rw [if_pos empty] at direct
        cases direct
        rfl
      · rw [if_neg empty] at direct
        split at direct <;> cases direct
    · rw [if_neg shape] at direct
      cases direct
      rfl
  · rw [sameMachine]
    exact .inr ⟨fast, i, t, r, reached, got, by rw [sameIteration]; exact done⟩

/-- An observation of every individual call, with no free choice of its
post-state. Each next input is the concrete readback of the previous output. -/
inductive Observed (test : Lengths → Totals → Reader → Memory → Word → Outcome Totals → Prop)
    (base : Bases) (n : Lengths) (tp sp : Word) :
    Memory → List (Word × Word) → Memory → Prop where
  | nil (m : Memory) : Observed test base n tp sp m [] m
  | cons {mem final : Memory} {lo hi : Word} {t u : Totals}
      {tail : List (Word × Word)} {snap : Word → Totals → Memory} :
      validRange n lo hi →
      Represents mem tp t →
      (∀ i : Word, ∀ v, i.toNat < (hi - lo).toNat → LocalWrites mem (snap i v) base n .carry tp sp) →
      test (sliceLengths (hi - lo)) t (fun i v => fetchRow (snap i v) base lo (hi - lo) i)
        mem tp ⟨u, hi - lo, 0⟩ →
      Observed test base n tp sp (writeFields mem tp u slots) tail final →
      Observed test base n tp sp mem ((lo, hi) :: tail) final

variable {base : Bases} {tp sp : Word} {m last : Memory} {ranges : List (Word × Word)}

attribute [local irreducible] machine
theorem everyCall
    {test : Lengths → Totals → Reader → Memory → Word → Outcome Totals → Prop}
    (observe : ∀ {shape t reader mem p result}, shape.valid → Represents mem p t →
      (machine shape t reader).returns .entry result → test shape t reader mem p result)
    (input : Represents m tp caller) (calls : Calls base n tp sp m ranges last) :
    Observed test base n tp sp m ranges last := by
  induction calls generalizing caller with
  | nil => exact .nil _
  | @cons mem last lo hi t u tail order snap good prior writes run perm _ ih =>
    rw [input.read] at prior
    cases Option.some.inj prior
    unfold fromMemory at run
    rw [orderIndependent input.toValid mem u perm (.refl slots)] at ih
    exact .cons good input writes (observe (sliceShape good) input run)
      (ih (orderedWriteback input.toValid mem u (.refl slots)).1)

#print axioms lastEdge
#print axioms everyCall
end NiuePay.A64.Grouped
