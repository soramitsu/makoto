import SearchC
import PlainTrace

/-!
A bucket index can be wrong even when the selected values are identical.
Recover the first match from the descriptor lengths and byte comparisons
themselves. Reject missing, excess or reordered probes. The hash prefix
and the addresses of both operands are checked by PlainTrace.
-/
namespace NativeProof.PlainDecision
open GetAllocation (Bytes)
open SearchRead (Chain bucket find)
open TableReplay (inputs reports decode)
open HistoryTable (keyOK)
open PlainTrace (Sample Frame)

inductive Token where
  | probe (entry length : Nat)
  | byte (value : Int)
  deriving DecidableEq

-- Outer none is a malformed trace. A successful miss is some none.
def scan (width limit i : Nat) (pending : Option Nat) : List Token → Option (Option Nat)
  | [] => match pending with
    | none => if i = limit then some none else none
    | some 0 => some (some i)
    | some (_+1) => none
  | .probe j n :: tail =>
    if pending = none ∧ i < limit ∧ i = j then
      if n = width then scan width limit i (some n) tail
      else scan width limit (i+1) none tail
    else none
  | .byte a :: .byte b :: tail =>
    match pending with
    | some (left+1) =>
      if a = b then scan width limit i (some left) tail
      else scan width limit (i+1) none tail
    | _ => none
  | .byte _ :: _ => none

def pairs : Bytes → Bytes → List Token
  | a :: xs, b :: ys => .byte a :: .byte b :: if a = b then pairs xs ys else []
  | _, _ => []

def visits (k : Bytes) (i : Nat) : Chain → List Token
  | [] => []
  | (a, _) :: xs =>
    .probe i a.length :: ((if a.length = k.length then pairs a k else []) ++
      if a = k then [] else visits k (i+1) xs)

private theorem compare (w n i : Nat) (a b : Bytes) (size : a.length = b.length)
    (tail : List Token) :
    scan w n i (some a.length) (pairs a b ++ tail) =
      if a = b then (if tail = [] then some (some i) else none)
      else scan w n (i+1) none tail := by
  induction a generalizing b with
  | nil =>
    cases b with
    | cons => simp at size
    | nil =>
      cases tail with
      | nil => rfl
      | cons t ts =>
        cases t with
        | probe => simp [pairs, scan]
        | byte =>
          cases ts with
          | nil => rfl
          | cons s ss => cases s <;> rfl
  | cons a xs ih =>
    cases b with
    | nil => simp at size
    | cons b ys =>
      simp only [List.length_cons, Nat.succ.injEq] at size
      by_cases same : a = b
      · subst b
        simpa [pairs, scan] using ih ys size
      · simp [pairs, scan, same]

theorem first (k : Bytes) (i : Nat) (xs : Chain) :
    scan k.length (i + xs.length) i none (visits k i xs) =
      some ((find xs k).map (i + ·)) := by
  induction xs generalizing i with
  | nil => simp [scan, visits, find]
  | cons e xs ih =>
    obtain ⟨a, v⟩ := e
    have room : i < i + ((a, v) :: xs).length := by simp
    have next : i + ((a, v) :: xs).length = i+1 + xs.length := by simp; omega
    rw [visits, scan, if_pos ⟨rfl, room, rfl⟩, find]
    by_cases hit : a = k
    · subst a
      rw [if_pos rfl, if_pos rfl, if_pos rfl, compare _ _ _ _ _ rfl]
      simp [SearchRead.equalIff]
    · have skip : SearchRead.equal a k ≠ true := mt (SearchRead.equalIff _ _).mp hit
      rw [if_neg hit, if_neg skip]
      have step : (find xs k).map (i+1 + ·) = ((find xs k).map Nat.succ).map (i + ·) := by
        cases find xs k <;> simp [Nat.add_comm, Nat.add_left_comm]
      by_cases len : a.length = k.length
      · rw [if_pos len, if_pos len, compare _ _ _ _ _ len, if_neg hit, next, ih, step]
      · rw [if_neg len, if_neg len, List.nil_append, next, ih, step]

structure Window where
  width : Nat
  limit : Nat
  trace : List Token
  deriving DecidableEq

def result (w : Window) := scan w.width w.limit 0 none w.trace

def expected (x : Chain × Bytes) : Window :=
  ⟨x.2.length, x.1.length, visits x.2 0 x.1⟩

def sample : Sample → Token
  | .probe _ _ _ j d => .probe j d.len
  | .read _ _ b => .byte b

def recorded (f : Frame) : Window :=
  ⟨f.query.len, f.selected.len, (f.data.drop f.query.len).map sample⟩

def Valid (x : Chain × Bytes) :=
  x.1.length < 2^64 ∧ (∀ e ∈ x.1, keyOK e.1) ∧ keyOK x.2

theorem projected (x : Chain × Bytes) (valid : Valid x) :
    result (expected x) = SearchC.locate x.1 x.2 := by
  rw [SearchC.located _ _ valid.1 valid.2.1 valid.2.2]
  simpa [result, expected] using first x.2 0 x.1

-- Pre-call chains come from the preceding table replay. A later
-- replacement or removal must never supply its own search inputs.
def casesBefore : List (Chain × Bytes) :=
  (inputs.zip (HistoryTable.initial :: reports.map decode)).map fun (input, before) =>
    (before.buckets (bucket input.key), input.key)

def choices := casesBefore.map fun x => find x.1 x.2

theorem inventory : casesBefore.length = 35 ∧ (choices.filterMap id).length = 16 := by
  decide +kernel

theorem decisions :
    (casesBefore.map expected).map result = choices.map some ∧
    (casesBefore.map expected).map result = casesBefore.map (fun x => SearchC.locate x.1 x.2) := by
  have valid : ∀ x ∈ casesBefore, Valid x := by
    unfold Valid keyOK
    decide +kernel
  constructor
  · rw [List.map_map, choices, List.map_map]
    apply List.map_congr_left
    intro x member
    simpa [expected, result] using first x.2 0 x.1
  · rw [List.map_map]
    exact List.map_congr_left fun x mem => projected x (valid x mem)

theorem observed {fs : List Frame} {answers : List (Option Nat)}
    (same : fs.map recorded = casesBefore.map expected) (returned : answers = choices) :
    (fs.map recorded).map result = answers.map some ∧
    (fs.map recorded).map result = casesBefore.map (fun x => SearchC.locate x.1 x.2) := by
  rw [same, returned]
  exact decisions

theorem controls :
    scan 0 1 0 none [.probe 0 0] = some (some 0) ∧
    scan 0 1 0 none [] = none ∧
    scan 1 1 0 none [.probe 0 1, .byte 4] = none ∧
    scan 1 1 0 none [.probe 0 1, .byte 4, .byte 5] = some none ∧
    scan 1 1 0 none [.probe 1 1, .byte 4, .byte 4] = none ∧
    scan 1 2 0 none [.probe 0 1, .byte 4, .byte 4, .probe 1 2] = none := by decide +kernel

run_cmd do
  checkNativeProofAxioms ``first
  checkNativeProofAxioms ``projected
  checkNativeProofAxioms ``inventory
  checkNativeProofAxioms ``decisions
  checkNativeProofAxioms ``observed
  checkNativeProofAxioms ``controls

end NativeProof.PlainDecision
