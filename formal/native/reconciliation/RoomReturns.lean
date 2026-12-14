import RoomMemory

/-!
Recover the actual last edge of a returning batch and its reached loop
state. Lift an observation about a single return to each call in the
million-row execution, preserving the caller's exact memory between calls.
-/
namespace NiuePay.A64.Room
open NiuePay.Batch ColumnMemory RecordMemory
set_option maxRecDepth 8192
set_option maxHeartbeats 250000

abbrev Reader := Word → Totals → Option Row

variable {n : Lengths} {caller : Totals} {read : Reader} {out : Outcome Totals}

attribute [local irreducible] entry iteration fromMemory

/-- A returning path either ends at entry or reaches a particular live head
and reads the row at that index. The reader is the same on the entire path. -/
theorem lastEdge (run : (machine n caller read).returns .entry out) :
    entry n caller = some (.done out) ∨
    ∃ fast i t r, (machine n caller read).path .entry (.head fast i t) ∧
      read i t = some r ∧ iteration fast n i t r = some (.ret out) := by
  obtain ⟨last, path, _, seen⟩ := run
  cases last with
  | entry | head => contradiction
  | returned result =>
    change some result = some out at seen
    cases Option.some.inj seen
    have step : ∃ prev, (prev = .entry ∨ (machine n caller read).path .entry prev) ∧
        (machine n caller read).next prev = some (.returned out) := by
      cases path with
      | single edge => exact ⟨_, .inl rfl, edge⟩
      | tail before edge => exact ⟨_, .inr before, edge⟩
    obtain ⟨prev, reached, edge⟩ := step
    cases prev with
    | returned => contradiction
    | entry =>
      left
      simp only [machine] at edge
      cases cut : entry n caller with
      | none => rw [cut] at edge; contradiction
      | some c =>
        rw [cut] at edge
        cases c with
        | loop fast i t =>
          change some (RoomPhase.head fast i t) = some (.returned out) at edge
          cases Option.some.inj edge
        | done x =>
          change some (RoomPhase.returned x) = some (.returned out) at edge
          cases edge
          rfl
    | head fast i t =>
      right
      simp only [machine] at edge
      cases got : read i t with
      | none => rw [got] at edge; contradiction
      | some r =>
        refine ⟨fast, i, t, r, reached.resolve_left (by simp), got, ?_⟩
        rw [got, Option.bind_some] at edge
        cases it : iteration fast n i t r with
        | none => rw [it] at edge; contradiction
        | some e =>
          rw [it] at edge
          cases e with
          | more j v =>
            change some (RoomPhase.head fast j v) = some (.returned out) at edge
            cases Option.some.inj edge
          | ret x =>
            change some (RoomPhase.returned x) = some (.returned out) at edge
            cases edge
            rfl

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
      (∀ i : Word, ∀ v, i.toNat < (hi - lo).toNat → LocalWrites mem (snap i v) base n .pay tp sp) →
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
  | @cons mem last lo hi count t u tail order snap guard prior writes run perm _ ih =>
    rw [input.read] at prior
    cases Option.some.inj prior
    rw [wrapperGuard] at guard
    split at guard
    · rename_i good
      cases Option.some.inj guard
      unfold fromMemory at run
      rw [orderIndependent input.toValid mem u perm (.refl slots)] at ih
      exact .cons good input writes (observe (sliceShape good) input run)
        (ih (orderedWriteback input.toValid mem u (.refl slots)).1)
    · contradiction

#print axioms lastEdge
#print axioms everyCall
end NiuePay.A64.Room
