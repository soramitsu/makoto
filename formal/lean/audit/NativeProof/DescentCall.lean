import audit.NativeProof.DescentMove

namespace NativeProof.Descent

structure Slice where
  seq : Nat
  start : Nat
  stop : Nat

/-- The observable queries on the interned typed terms used by one call check. -/
structure Table where
  number : Nat → Option Int
  isLength : Nat → Bool
  step : Nat → Option Step
  div : Nat → Option (Nat × Nat)
  slice : Nat → Option Slice
  lenKey : Nat → Nat
  subKey : Nat → Nat → Nat
  facts : List IndexedFact

/-- Interpretation requirements are local to the queried symbol kind. Other keys
can denote arbitrary values. `lenKey` and `subKey` are the two intern operations
performed by the call checker itself. -/
structure Interprets (t : Table) (value : Nat → Int) (seq : Nat → List Int) : Prop where
  number : ∀ k n, t.number k = some n → value k = n
  isLength : ∀ k, t.isLength k = true → 0 ≤ value k
  step : ∀ k s, t.step k = some s → value k = applyStep s.op (value s.left) (value s.delta)
  div : ∀ k a b, t.div k = some (a, b) → value k = value a / value b
  slice : ∀ k s, t.slice k = some s →
    seq k = Makoto.Seq.subrange (seq s.seq) (value s.start) (value s.stop)
  lenKey : ∀ s, value (t.lenKey s) = Makoto.Seq.len (seq s)
  subKey : ∀ h l, value (t.subKey h l) = value h - value l
  facts : ∀ f ∈ t.facts, f.valid value

def Table.bound (t : Table) (k : Nat) (n : Int) : Bool :=
  match t.number k with
  | some x => decide (n ≤ x)
  | none =>
    let start : Bounds := ⟨if t.isLength k then some 0 else none, false⟩
    let out := t.facts.foldl (Bounds.step t.number k) start
    out.lower.any fun v => decide (v ≥ n) || (out.nonzero && v == 0 && n == 1)

theorem bound_sound {t : Table} {value seq} (model : Interprets t value seq) (k : Nat) (n : Int)
    (ok : t.bound k n = true) : n ≤ value k := by
  cases num : t.number k with
  | some c =>
    simpa [Table.bound, num, model.number _ _ num] using ok
  | none =>
    let start : Bounds := ⟨if t.isLength k then some 0 else none, false⟩
    have hstart : start.valid (value k) := by
      cases h : t.isLength k <;> simp [start, Bounds.valid, h]
      exact model.isLength k h
    apply scan_sound value _ model.number k start _ n hstart model.facts
    change (match t.number k with | some x => decide (n ≤ x) | none => _) = true at ok
    simp only [num] at ok
    let out := t.facts.foldl (Bounds.step t.number k) start
    change (out.lower.any _) = true at ok
    change out.accepts n
    cases lo : out.lower with
    | none => simp [lo] at ok
    | some v =>
      refine ⟨v, (by simp [lo]), ?_⟩
      simpa [lo, Bool.or_eq_true, Bool.and_eq_true, and_assoc] using ok

inductive Call
  | scalar (old new : Nat)
  | interval (high low newHigh newLow : Nat)
  | sequence (old new : Nat)

def Table.moves (t : Table) (op : Direction) (new old : Nat) :=
  moved t.step t.bound op old moveLimit new false

def Table.acceptsCall (t : Table) : Call → Bool
  | .scalar old new =>
    match t.div new with
    | some (base, divisor) => base == old &&
      (t.number divisor).any (fun d => d ≥ minDivisor) && t.bound old minDividend
    | none =>
      match t.step new with
      | some ⟨.sub, base, delta⟩ => base == old &&
        (t.number delta).any (fun d => d > 0) && t.bound old minDecrementBase
      | _ => false
  | .interval high low newHigh newLow =>
    ((newLow == low && t.moves .sub newHigh high) ||
      (newHigh == high && t.moves .add newLow low)) &&
      (ordered low high t.facts || t.bound (t.subKey high low) 0)
  | .sequence old new =>
    match t.slice new with
    | none => false
    | some sl => sl.seq == old && t.number sl.start == some 0 &&
      t.moves .sub sl.stop (t.lenKey old) && t.bound (t.lenKey old) minPrefixLength

def measures (v : Nat → Int) (seq : Nat → List Int) : Call → Int × Int
  | .scalar old new => (v old, v new)
  | .interval high low newHigh newLow => (v high - v low, v newHigh - v newLow)
  | .sequence old new => (Makoto.Seq.len (seq old), Makoto.Seq.len (seq new))

private theorem number_any {x : Option Int} {p : Int → Bool} (h : x.any p = true) :
    ∃ n, x = some n ∧ p n = true := by
  cases x <;> simp_all

/-- Every accepted call strictly decreases the exact natural rank of the
canonical declaration, including when an interval crosses or a prefix is empty. -/
theorem call_decreases {t : Table} {v seq} (model : Interprets t v seq) (call : Call)
    (ok : t.acceptsCall call = true) :
    ((measures v seq call).2 + 1).toNat < ((measures v seq call).1 + 1).toNat := by
  have moveOk (op : Direction) (new old : Nat) (ok : t.moves op new old = true) :=
    strict_move v _ _ _ _ _ model.step (bound_sound model) ok
  cases call with
  | scalar old new =>
    change (v new + 1).toNat < (v old + 1).toNat
    cases div : t.div new with
    | some ab =>
      obtain ⟨a, b⟩ := ab
      simp [Table.acceptsCall, div, Bool.and_eq_true] at ok
      obtain ⟨⟨rfl, coef⟩, bound⟩ := ok
      obtain ⟨d, hd, two⟩ := number_any coef
      rw [model.div _ _ _ div, model.number _ _ hd]
      exact Source.positive_quotient_descent _ _ (bound_sound model _ _ bound) (of_decide_eq_true two)
    | none =>
      cases shape : t.step new with
      | none => simp [Table.acceptsCall, div, shape] at ok
      | some s =>
        obtain ⟨op, a, b⟩ := s
        cases op with
        | add => simp [Table.acceptsCall, div, shape] at ok
        | sub =>
          simp [Table.acceptsCall, div, shape, Bool.and_eq_true] at ok
          obtain ⟨⟨rfl, coef⟩, bound⟩ := ok
          obtain ⟨d, hd, pos⟩ := number_any coef
          rw [model.step _ _ shape]
          simp only [applyStep, model.number _ _ hd]
          exact edge_decreases (.scalar _ _ (bound_sound model _ _ bound) (of_decide_eq_true pos))
  | interval high low newHigh newLow =>
    simp [Table.acceptsCall, Bool.and_eq_true, Bool.or_eq_true] at ok
    obtain ⟨motion, bound⟩ := ok
    have base : 0 ≤ v high - v low := by
      rcases bound with h | h
      · have := ordered_sound v _ _ _ model.facts h
        omega
      · simpa [model.subKey] using bound_sound model _ _ h
    apply Makoto.Termination.embedLast
    refine ⟨base, ?_⟩
    change v newHigh - v newLow < v high - v low
    rcases motion with ⟨rfl, movedHi⟩ | ⟨rfl, movedLo⟩
    · have := moveOk _ _ _ movedHi
      simp only [distance] at this
      omega
    · have := moveOk _ _ _ movedLo
      simp only [distance] at this
      omega
  | sequence old new =>
    cases sl : t.slice new with
    | none => simp [Table.acceptsCall, sl] at ok
    | some s =>
      simp [Table.acceptsCall, sl, Bool.and_eq_true] at ok
      obtain ⟨⟨⟨hseq, start⟩, advance⟩, base⟩ := ok
      have stop := moveOk _ _ _ advance
      have length := bound_sound model _ _ base
      simp only [distance, model.lenKey] at stop length
      change (Makoto.Seq.len (seq new) + 1).toNat < (Makoto.Seq.len (seq old) + 1).toNat
      rw [model.slice _ _ sl, hseq, model.number _ _ start]
      apply Makoto.Termination.embedLast
      simp only [Makoto.Seq.len, Makoto.Seq.subrange, Int.toNat_zero, List.drop_zero,
        Nat.sub_zero, List.length_take, minPrefixLength] at *
      omega

end NativeProof.Descent
