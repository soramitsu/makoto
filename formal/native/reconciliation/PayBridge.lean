import Bridge
import ByteBatch
import PayExecution

namespace NiuePay.A64
open NiuePay.Batch ColumnMemory

theorem payTransitions :
    payDecodedMachine payBytes = decodedMachine linkedBytes := by
  funext n t rows
  rw [payDecoded, decoded]

/-- The changed guard order and the two specialized paths preserve the
exact rejection code, accepted length and all twelve words of the record. -/
theorem sixWay (n : Lengths) (t : Totals) (rows : List Row)
    (size : n.valid → rows.length = n.kind.toNat) :
    ∃ out, BatchPost n t rows out ∧
      ∀ m ∈ [payMachine, payDecodedMachine payBytes, coreMachine, carryMachine,
             decodedMachine linkedBytes, carryDecodedMachine carryBytes],
        (m n t rows).returns .entry out ∧
        (∀ other, (m n t rows).returns .entry other → out = other) := by
  obtain ⟨out, post, shared⟩ := fourWay n t rows size
  refine ⟨out, post, ?_⟩
  rw [payCore, payTransitions]
  intro m member
  apply shared
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member ⊢
  rcases member with h | h | rest
  · exact .inl h
  · exact .inr (.inr (.inl h))
  · exact rest

/-- Fetch rows directly from eight byte buffers. Local writes to the
caller record or private frame can differ at every reached head. -/
theorem payFromBytes {m : Memory} {base : Bases} {n : Lengths} {rows : List Row}
    {lo hi tp sp : Word} {snapshot : Word → Totals → Memory}
    (t : Totals) (backing : Backing m base n rows) (good : validRange n lo hi)
    (writes : ∀ i : Word, ∀ u, i.toNat < (hi - lo).toNat →
      LocalWrites m (snapshot i u) base n .pay tp sp) :
    let slice := sliceLengths (hi - lo)
    let selected := selection rows lo hi
    let code := byteMachine payEntryRun payIterationRun payBytes slice t snapshot base lo
    ∃ out, (payMachine slice t selected).returns .entry out ∧ code.returns .entry out ∧
      (∀ other, (payMachine slice t selected).returns .entry other → out = other) ∧
      (∀ other, code.returns .entry other → out = other) ∧ BatchPost slice t selected out := by
  dsimp only
  rw [byteMachine_afterWrites payEntryRun payIterationRun payBytes t backing good writes]
  exact payExecution _ t _ (fun _ => sliceSize backing good)

/-- Successive successful calls on the same initialized backing columns.
The range guard is checked separately at every call. -/
inductive ByteRuns (m : Memory) (base : Bases) (n : Lengths) :
    Totals → List (Word × Word) → Totals → Prop where
  | nil (t) : ByteRuns m base n t [] t
  | cons {lo hi count t u tail final} :
      wrapper n lo hi = some count →
      (byteMachine payEntryRun payIterationRun payBytes (sliceLengths count) t
        (fun _ _ => m) base lo).returns .entry ⟨u, hi - lo, 0⟩ →
      ByteRuns m base n u tail final → ByteRuns m base n t ((lo, hi) :: tail) final

theorem byteCalls {m : Memory} {base : Bases} {n : Lengths} {rows : List Row}
    {t final : Totals} {ranges : List (Word × Word)} (backing : Backing m base n rows)
    (calls : ByteRuns m base n t ranges final) :
    Runs (payDecodedMachine payBytes) n rows t ranges final := by
  induction calls with
  | nil => exact .nil _
  | cons check run _ ih =>
    rw [byteMachine_wrapper payEntryRun payIterationRun payBytes _ backing check] at run
    exact .cons check run ih

theorem payMillion {m : Memory} {base : Bases} {n : Lengths} {rows : List Row}
    {final : Totals} (backing : Backing m base n rows) (million : rows.length = 1000000)
    (calls : ByteRuns m base n blank measuredRanges final) :
    Runs payMachine n rows blank measuredRanges final ∧
    Exact step blank rows ⟨final, n.kind, 0⟩ ∧ (∀ r ∈ rows, r.valid) ∧
    Sums blank final (fun weight => (rows.map weight).sum) ∧
    wide final.ch final.cl + wide final.wh final.wl = wide final.sh final.sl := by
  have linked := byteCalls backing calls
  rw [payTransitions] at linked
  rw [payCore]
  exact executedMillion backing.size million linked

#print axioms sixWay
#print axioms payFromBytes
#print axioms payMillion
end NiuePay.A64
