import DeferredLoop

/-!
The three adaptive row heads are distinct. The entry chooses one of them,
and each backedge must restore that same head with the new live index and
totals. The local path equations below are hypotheses about the lifted
instructions. This module proves the composition, without importing SMT
results, machine code, or a proof for a different batch implementation.

The sample count can be any word. Safety of the initial sample reads, the
representation of live state, the memory model and ABI are external.
-/
namespace NiuePay.A64.Adaptive
open NiuePay.Batch Deferred
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

inductive Head where
  | checked
  | regular
  | mixed

inductive Stop where
  | done (out : Outcome Totals)
  | loop (head : Head) (i : Word) (d : Totals)

def mixed (n : Lengths) (changes : Word) : Bool :=
  decide (1024 ≤ n.kind.toNat ∧ 96 ≤ changes.toNat)

def head (useMixed fast : Bool) : Head :=
  if fast then (if useMixed then .mixed else .regular) else .checked

def tag (useMixed : Bool) : Cut → Stop
  | .done out => .done out
  | .loop fast i d => .loop (head useMixed fast) i d

/-- None represents a stuck path. A row path receives the opening totals s
and its live accumulator d, which have different roles on a fast path. -/
structure Paths where
  enter : Lengths → Totals → Word → Option Stop
  row : Head → Lengths → Totals → Totals → Word → Row → Option Stop

/-- The four local obligations. Only the in-bounds part of each row equation
is used. Returning to a different loop head is outside this interface. -/
structure Equations (p : Paths) : Prop where
  entry : ∀ n s changes,
    p.enter n s changes = some (tag (mixed n changes) (entrySpec n s))
  regular : ∀ (n : Lengths) s d i r, i < n.kind →
    p.row .regular n s d i r = some (tag false (fastSpec n s d i r))
  mixedRow : ∀ (n : Lengths) s d i r, i < n.kind →
    p.row .mixed n s d i r = some (tag true (fastSpec n s d i r))
  checked : ∀ (n : Lengths) s d i r, i < n.kind →
    p.row .checked n s d i r = some (tag false (slowSpec n d i r))

def walk (p : Paths) (n : Lengths) (s : Totals) (read : Nat → Option Row) :
    Nat → Option Stop → Option (Outcome Totals)
  | _, none => none
  | _, some (.done out) => some out
  | 0, some (.loop _ _ _) => none
  | fuel+1, some (.loop h i d) =>
    match read i.toNat with
    | none => none
    | some r => walk p n s read fuel (p.row h n s d i r)

def call (p : Paths) (n : Lengths) (s : Totals) (rows : List Row) (changes : Word) :=
  walk p n s (fun j => rows[j]?) n.kind.toNat (p.enter n s changes)

def nextCut (fast : Bool) (n : Lengths) (s d : Totals) (i : Word) (r : Row) :=
  if fast then fastSpec n s d i r else slowSpec n d i r

variable {p : Paths}

theorem row (h : Equations p) (useMixed fast : Bool) (n : Lengths)
    (s d : Totals) (i : Word) (r : Row) (lt : i < n.kind) :
    p.row (head useMixed fast) n s d i r =
      some (tag useMixed (nextCut fast n s d i r)) := by
  cases fast with
  | true =>
    cases useMixed
    · exact h.regular n s d i r lt
    · exact h.mixedRow n s d i r lt
  | false =>
    change p.row .checked n s d i r = some (tag useMixed (slowSpec n d i r))
    rw [h.checked n s d i r lt]
    unfold slowSpec
    cases step d r
    dsimp only
    split
    · split <;> rfl
    · rfl

/-- A nonterminal cut must account for all remaining iterations. -/
def remaining (n : Lengths) (fuel : Nat) : Cut → Prop
  | .done _ => True
  | .loop _ i _ => i.toNat + fuel = n.kind.toNat

theorem advance (fast : Bool) (n : Lengths) (s d : Totals) (i : Word) (r : Row)
    (fuel : Nat) (left : i.toNat + (fuel + 1) = n.kind.toNat) :
    remaining n fuel (nextCut fast n s d i r) := by
  have inc : (i+1).toNat + fuel = n.kind.toNat := by
    have bound := n.kind.isLt
    rw [BitVec.toNat_add]
    change (i.toNat + 1) % 2^64 + fuel = _
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  cases fast with
  | true =>
    change remaining n fuel (fastSpec n s d i r)
    unfold fastSpec
    split
    · split
      · trivial
      · exact inc
    · trivial
  | false =>
    change remaining n fuel (slowSpec n d i r)
    unfold slowSpec
    cases step d r
    dsimp only
    split
    · split
      · trivial
      · exact inc
    · trivial

def fastModel : Fast := fun n s d i r => some (fastSpec n s d i r)
def slowModel : Slow := fun n d i r => some (slowSpec n d i r)
def entryModel : Entry := fun n s => some (entrySpec n s)

/-- The concrete choice of head is preserved until the first terminal path.
Missing input causes the same stuck result on both sides. -/
theorem simulation (h : Equations p) (useMixed : Bool) (n : Lengths) (s : Totals)
    (read : Nat → Option Row) (fuel : Nat) (c : Cut) (bound : remaining n fuel c) :
    walk p n s read fuel (some (tag useMixed c)) =
      Deferred.walk fastModel slowModel n s read fuel (some c) := by
  induction fuel generalizing c with
  | zero => cases c <;> rfl
  | succ k ih =>
    cases c with
    | done => rfl
    | loop fast i d =>
      change i.toNat + (k+1) = n.kind.toNat at bound
      have lt : i < n.kind := BitVec.lt_def.mpr (by omega)
      cases rd : read i.toNat with
      | none => simp only [tag, walk, Deferred.walk, rd]
      | some r =>
        simp only [tag, walk, Deferred.walk, rd, row h useMixed fast n s d i r lt]
        have eq := ih _ (advance fast n s d i r k bound)
        cases fast <;> exact eq

theorem agreementRead (h : Equations p) (n : Lengths) (s : Totals)
    (rows : List Row) (changes : Word) (size : n.valid → rows.length = n.kind.toNat)
    (read : Nat → Option Row) (good : ∀ j, j < n.kind.toNat → read j = rows[j]?) :
    walk p n s read n.kind.toNat (p.enter n s changes) = DeltaTotal.run n s rows := by
  have start : remaining n n.kind.toNat (entrySpec n s) := by
    unfold entrySpec
    split
    · split
      · trivial
      · split <;> simp [remaining]
    · trivial
  rw [h.entry, simulation h _ _ _ _ _ _ start]
  exact Deferred.agreementRead entryModel fastModel slowModel (fun _ _ => rfl)
    (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) n s rows size read good

theorem agreement (h : Equations p) (n : Lengths) (s : Totals) (rows : List Row)
    (changes : Word) (size : n.valid → rows.length = n.kind.toNat) :
    call p n s rows changes = DeltaTotal.run n s rows :=
  agreementRead h n s rows changes size (fun j => rows[j]?) (fun _ _ => rfl)

theorem independent (h : Equations p) (n : Lengths) (s : Totals) (rows : List Row)
    (a b : Word) (size : n.valid → rows.length = n.kind.toNat) :
    call p n s rows a = call p n s rows b := by
  rw [agreement h n s rows a size, agreement h n s rows b size]

theorem batch (h : Equations p) (n : Lengths) (s : Totals) (rows : List Row)
    (changes : Word) (size : n.valid → rows.length = n.kind.toNat) :
    ∃ out, call p n s rows changes = some out ∧ BatchPost n s rows out ∧
      (roomLoop step n s rows).returns .entry out := by
  rw [agreement h n s rows changes size]
  exact DeltaTotal.batch n s rows size

/-- Neither exit through entry needs a hypothesis about the row reader. -/
theorem immediate (h : Equations p) (n : Lengths) (s : Totals)
    (changes : Word) (read : Nat → Option Row) (stop : ¬n.valid ∨ n.kind = 0) :
    walk p n s read n.kind.toNat (p.enter n s changes) =
      some ⟨s, 0, if n.valid then 0 else 7⟩ := by
  rw [h.entry, entrySpec]
  by_cases ok : n.valid
  · rw [if_pos ok, if_pos (stop.resolve_left (fun no => no ok)), if_pos ok, tag, walk]
  · rw [if_neg ok, if_neg ok, tag, walk]

open DeltaStream (shape Report observe)

/-- The remaining chunk count distinguishes repeated chunks, even if their
opening totals coincide. The accepted count is an unbounded natural number. -/
abbrev Sample := Nat → Totals → List Row → Word

def drive (p : Paths) (sample : Sample) (s : Totals) (k : Nat) : List (List Row) → Option Report
  | [] => some ⟨s, k, 0⟩
  | rows :: rest =>
    match call p (shape rows.length) s rows (sample rest.length s rows) with
    | none => none
    | some out =>
      let next := k + out.accepted.toNat
      if out.code = 0 then drive p sample out.totals next rest
      else some ⟨out.totals, next, out.code⟩

private theorem sized {n : Nat} (small : n ≤ 65535) :
    (shape n).valid → n = (shape n).kind.toNat := by
  intro _
  change n = (BitVec.ofNat 64 n).toNat
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem chunks (h : Equations p) (sample : Sample) (s : Totals) (k : Nat)
    (parts : List (List Row)) (small : ∀ xs ∈ parts, xs.length ≤ 65535) :
    drive p sample s k parts = some (observe s k parts.flatten) := by
  rw [← DeltaStream.chunks _ _ _ small]
  induction parts generalizing s k with
  | nil => rfl
  | cons xs rest ih =>
    rw [drive, agreement h _ _ _ _ (sized (small xs (by simp))), DeltaStream.drive]
    have tail : ∀ ys ∈ rest, ys.length ≤ 65535 := fun ys hy => small ys (by simp [hy])
    cases DeltaTotal.run (shape xs.length) s xs with
    | none => rfl
    | some out => simp only [ih _ _ tail]

theorem regroup {other : Paths} (h : Equations p) (g : Equations other)
    (a b : Sample) (s : Totals) (left right : List (List Row))
    (small : ∀ xs ∈ left, xs.length ≤ 65535) (tiny : ∀ xs ∈ right, xs.length ≤ 65535)
    (same : left.flatten = right.flatten) :
    drive p a s 0 left = drive other b s 0 right := by
  rw [chunks h _ _ _ _ small, chunks g _ _ _ _ tiny, same]

theorem retry (h : Equations p) {xs : List Row} {s : Totals} {out : Outcome Totals}
    (a b : Word) (small : xs.length ≤ 65535)
    (actual : call p (shape xs.length) s xs a = some out) (bad : out.code ≠ 0) :
    let rest := xs.drop out.accepted.toNat
    call p (shape rest.length) out.totals rest b = some ⟨out.totals, 0, out.code⟩ := by
  rw [agreement h _ _ _ _ (sized small)] at actual
  dsimp only
  have few : (xs.drop out.accepted.toNat).length ≤ 65535 := by rw [List.length_drop]; omega
  rw [agreement h _ _ _ _ (sized few)]
  exact DeltaStream.retry small actual bad

namespace Controls

/-- Witness consistency of the path interface independently of any binary. -/
theorem consistent : ∃ paths, Equations paths := by
  let paths : Paths := {
    enter := fun n s a => some (tag (mixed n a) (entrySpec n s))
    row := fun h n s d i r => some (match h with
      | .checked => tag false (slowSpec n d i r)
      | .regular => tag false (fastSpec n s d i r)
      | .mixed => tag true (fastSpec n s d i r))
  }
  exact ⟨paths, fun _ _ _ => rfl, fun _ _ _ _ _ _ => rfl,
    fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩

theorem thresholds :
    mixed (shape 1023) 256 = false ∧ mixed (shape 1024) 95 = false ∧
    mixed (shape 1024) 96 = true := ⟨rfl, rfl, rfl⟩

def receipt : Row := ⟨0, 0, 0, 0, 0, 0, 0, 4⟩

/-- An accepted nonterminal row cannot backedge to the other fast head,
even though the resulting totals and eventual outcomes coincide. -/
theorem separate (h : Equations p) (s d : Totals) :
    p.row .mixed (shape 1024) s d 0 receipt ≠
      p.row .regular (shape 1024) s d 0 receipt := by
  rw [h.mixedRow _ _ _ _ _ (by decide), h.regular _ _ _ _ _ (by decide)]
  let next := DeltaLedger.advance d receipt
  change some (Stop.loop .mixed 1 next) ≠ some (Stop.loop .regular 1 next)
  intro clash
  have impossible := (Stop.loop.inj (Option.some.inj clash)).1
  cases impossible

end Controls

#print axioms row
#print axioms advance
#print axioms simulation
#print axioms agreementRead
#print axioms agreement
#print axioms independent
#print axioms batch
#print axioms immediate
#print axioms chunks
#print axioms regroup
#print axioms retry
#print axioms Controls.consistent
#print axioms Controls.thresholds
#print axioms Controls.separate
end NiuePay.A64.Adaptive
