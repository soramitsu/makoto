import AppendCore

/-!
The generated C helper grows a bucket and appends an owned entry,
or drops that entry and returns an allocation error. Its caller
converts the result tag into a Boolean. We model live entries and
drop calls, assuming exclusive access to the array, a correct ABI
and an allocator preserving the live prefix. The drop event records
the argument to the destructor, without modeling its internal frees.
-/
namespace NativeProof.AppendC
open SearchRead (Chain)
open AppendCore (Entry Report Result)
open HistoryTable (Space space space_sound)
open WideReserve (slots)
open ByteReserve (Word limit)

abbrev Grow := Nat → Nat → Nat → Bool → Space

def Correct (grow : Grow) : Prop :=
  ∀ len cap n deny, len ≤ cap → cap ≤ slots 48 → n < 2^64 →
    grow len cap n deny = AppendCore.allocate len cap n deny

structure Program where
  amount : Nat
  stride : Nat
  alignBytes : Nat
  negate : Bool
  release : Bool
  errorTag : Nat
  guardGE : Bool
  atEnd : Bool
  increment : Nat
  successTag : Nat
  comparedTag : Nat
  onMatch : Bool
  onMiss : Bool

def program : Program := @program@

def reply (p : Program) (tag : Nat) : Bool :=
  if tag = p.comparedTag then p.onMatch else p.onMiss

inductive Outcome where
  | abiMismatch
  | fault
  | invalid
  | returned (r : Report)
  deriving DecidableEq

private def word (n : Nat) := BitVec.ofNat 64 n

-- Distinguish an explicit guard failure from writing beyond capacity
-- or exposing an uninitialized slot. The projected destination may be
-- either the old length or zero. Only writes at the end extend the
-- contiguous initialized prefix.
def finish (p : Program) (xs : Chain) (e : Entry) (r : Space) : Outcome :=
  if (if p.negate then !r.ok else r.ok) then
    .returned (⟨xs, r.cap, r.calls, reply p p.errorTag⟩, if p.release then [e] else [])
  else
    let len := word xs.length
    let cap := word r.cap
    if (if p.guardGE then decide (len ≥ cap) else decide (len ≤ cap)) then .fault
    else
      let dest := if p.atEnd then len else 0
      let live := (len + word p.increment).toNat
      let entries := if dest = len then xs ++ [e] else xs.set dest.toNat e
      if dest < cap ∧ live ≤ entries.length then
        .returned (⟨entries.take live, r.cap, r.calls, reply p p.successTag⟩, [])
      else .invalid

def evaluate (p : Program) (grow : Grow) (xs : Chain) (cap : Nat) (e : Entry) (deny : Bool) :=
  if p.stride = 48 ∧ p.alignBytes = 8 then
    finish p xs e (grow xs.length cap p.amount deny)
  else .abiMismatch

def observed (grow : Grow) (xs : Chain) (cap : Nat) (e : Entry) (deny : Bool) : Option Report :=
  match evaluate program grow xs cap e deny with
  | .returned r => some r
  | _ => none

def run (grow : Grow) (xs : Chain) (cap : Nat) (e : Entry) (deny : Bool) : Option Result :=
  (observed grow xs cap e deny).map Prod.fst

-- The unsigned guard succeeds, the increment cannot wrap, and the
-- last byte of the new entry is within the post-growth allocation.
theorem bounds (n cap : Nat) (spare : n < cap) (budget : cap ≤ slots 48) :
    word n < word cap ∧
    (word n + word 1).toNat = n + 1 ∧
    (word n * 48).toNat + 48 = (n + 1) * 48 ∧
    (n + 1) * 48 ≤ cap * 48 ∧ cap * 48 ≤ limit := by
  have fit : cap * 48 ≤ limit := Nat.mul_le_of_le_div _ _ _ budget
  have small : limit < 2^64 := by decide
  have nc : (word n).toNat = n := Nat.mod_eq_of_lt (by omega)
  have cc : (word cap).toNat = cap := Nat.mod_eq_of_lt (by omega)
  refine ⟨?_, ?_, ?_, by omega, fit⟩
  · rwa [BitVec.lt_def, nc, cc]
  · rw [BitVec.toNat_add, nc, show (word 1).toNat = 1 by decide, Nat.mod_eq_of_lt (by omega)]
  · rw [BitVec.toNat_mul, nc, show (48 : Word).toNat = 48 by decide, Nat.mod_eq_of_lt (by omega)]
    omega

private theorem push (xs : Chain) (e : Entry) (r : Space) (ok : r.ok = true)
    (spare : xs.length < r.cap) (budget : r.cap ≤ slots 48) :
    finish program xs e r = .returned (⟨xs ++ [e], r.cap, r.calls, true⟩, []) := by
  obtain ⟨lt, inc, _⟩ := bounds _ _ spare budget
  have h : ¬word xs.length ≥ word r.cap := by
    change ¬word r.cap ≤ word xs.length
    rw [BitVec.le_def]
    exact Nat.not_le_of_gt (BitVec.lt_def.mp lt)
  have live : (xs ++ [e]).take (xs.length + 1) = xs ++ [e] :=
    List.take_of_length_le (by simp)
  simp [finish, program, reply, ok, h, lt, inc, live]

theorem owned (grow : Grow) (correct : Correct grow) (xs : Chain) (cap : Nat)
    (e : Entry) (deny : Bool) (room : xs.length ≤ cap) (budget : cap ≤ slots 48) :
    evaluate program grow xs cap e deny =
      .returned (let p := space xs.length cap true deny
        (⟨if p.ok then xs ++ [e] else xs, p.cap, p.calls, p.ok⟩, if p.ok then [] else [e])) := by
  have valid := space_sound xs.length cap true deny room budget
  change finish program xs e (grow xs.length cap 1 deny) = _
  rw [correct _ _ _ _ room budget (by decide), AppendCore.reserve_one _ _ _ room budget]
  dsimp only
  cases ok : (space xs.length cap true deny).ok with
  | false => simp [finish, program, reply, ok]
  | true => exact push _ _ _ ok (valid.2.2.2 ok) valid.2.1

-- Even with all requests granted, a full maximum-size bucket must
-- drop the entry and return failure without issuing a request.
theorem full (grow : Grow) (correct : Correct grow) (xs : Chain)
    (e : Entry) (deny : Bool) (size : xs.length = slots 48) :
    evaluate program grow xs (slots 48) e deny =
      .returned (⟨xs, slots 48, [], false⟩, [e]) := by
  rw [owned _ correct _ _ _ _ (Nat.le_of_eq size) (Nat.le_refl _)]
  simp only [size, HistoryTable.full_limit]
  rfl

theorem reports (grow : Grow) (correct : Correct grow) (xs : Chain) (cap : Nat)
    (e : Entry) (deny : Bool) (room : xs.length ≤ cap) (budget : cap ≤ slots 48) :
    observed grow xs cap e deny =
      AppendCore.resolve xs cap deny (AppendCore.start (AppendCore.selected AppendCore.helper) e) := by
  rw [observed, owned _ correct _ _ _ _ room budget, AppendCore.owned _ _ _ _ room budget]

theorem agrees (grow : Grow) (correct : Correct grow) (xs : Chain) (cap : Nat)
    (e : Entry) (deny : Bool) (room : xs.length ≤ cap) (budget : cap ≤ slots 48) :
    run grow xs cap e deny = AppendCore.run xs cap e deny := by
  rw [run, reports _ correct _ _ _ _ room budget, AppendCore.run]

@edits@

private def a : Entry := ([65], [1])
private def b : Entry := ([69], [2])

private def attempt (p : Program) (deny : Bool) :=
  evaluate p AppendCore.allocate [a] 1 b deny

theorem examples :
    attempt program true = .returned (⟨[a], 1, [96], false⟩, [b]) ∧
    attempt program false = .returned (⟨[a, b], 2, [96], true⟩, []) ∧
    evaluate program AppendCore.allocate [a] 2 b true =
      .returned (⟨[a, b], 2, [], true⟩, []) := by decide +kernel

theorem changedReservation :
    attempt reserveZero false = .fault ∧
    attempt reserveTwo false = .returned (⟨[a, b], 3, [144], true⟩, []) ∧
    attempt wrongStride false = .abiMismatch ∧
    attempt wrongAlignment false = .abiMismatch := by decide +kernel

theorem changedWrite :
    attempt inverted false = .returned (⟨[a], 2, [96], false⟩, [b]) ∧
    attempt missingDrop true = .returned (⟨[a], 1, [96], false⟩, []) ∧
    attempt wrongGuard false = .fault ∧
    attempt overwrite false = .invalid ∧
    attempt staleLength false = .returned (⟨[a], 2, [96], true⟩, []) := by decide +kernel

theorem changedReply :
    attempt badError true = .returned (⟨[a], 1, [96], true⟩, [b]) ∧
    attempt badSuccess false = .returned (⟨[a, b], 2, [96], false⟩, []) ∧
    attempt compareSuccess false = .returned (⟨[a, b], 2, [96], false⟩, []) ∧
    attempt hideFailure true = .returned (⟨[a], 1, [96], true⟩, [b]) ∧
    attempt hideSuccess false = .returned (⟨[a, b], 2, [96], false⟩, []) := by decide +kernel

run_cmd do
  checkNativeProofAxioms ``bounds
  checkNativeProofAxioms ``owned
  checkNativeProofAxioms ``full
  checkNativeProofAxioms ``reports
  checkNativeProofAxioms ``agrees
  checkNativeProofAxioms ``examples
  checkNativeProofAxioms ``changedReservation
  checkNativeProofAxioms ``changedWrite
  checkNativeProofAxioms ``changedReply

end NativeProof.AppendC
