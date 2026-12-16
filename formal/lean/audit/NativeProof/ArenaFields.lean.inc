import ArenaTrace
import ArenaLifetime

/-!
The C observer supplies each field's own address and all 24 bytes,
encoded as a single little-endian natural. Get the expected owner
identities from the checked transfer log. Get their actual addresses
from the allocation stream in the *same process*.
-/
namespace NativeProof.ArenaFields
open Arena (State Block Event Good run)
open ObservedHistory (index)

structure Target where
  bucket : Nat
  offset : Nat
  owner : Nat

abbrev Sample := Nat × Nat

def fields (call : PayloadReplay.Call) (bs : PayloadLedger.Buffers) : List Target :=
  (List.finRange 4).flatMap fun i =>
    let bucket := index bs.storage i
    (index call.buckets i).zipIdx.flatMap fun entry =>
      [⟨bucket, entry.2 * 48, entry.1.1⟩, ⟨bucket, entry.2 * 48 + 24, entry.1.2⟩]

def expected := List.zipWith fields PayloadReplay.recorded.calls PayloadLedger.buffers

theorem counts : expected.length = 35 ∧ expected.flatten.length = 306 := by decide +kernel

-- The fixture allocates exactly the incoming byte count. Each zero
-- capacity input here is represented by the all-zero vector.
def packed (b : Block) := b.base + 2^64 * (b.size + 2^64 * b.size)

abbrev Addressed (s : State) (t : Target) (cell : Nat) :=
  ∃ b ∈ s.live, b.serial = t.bucket ∧ t.offset + 24 ≤ b.size ∧ cell = b.base + t.offset

abbrev Referent (s : State) (id bits : Nat) :=
  if id = 0 then bits = 0 else
    ∃ b ∈ s.live, b.serial = id ∧ bits = packed b ∧
      (PayloadFixture.bank id).map List.length = some b.size

abbrev Matches (s : State) (t : Target) (v : Sample) :=
  Addressed s t v.1 ∧ Referent s t.owner v.2

abbrev Snapshot (s : State) (ts : List Target) (vs : List Sample) :=
  ts.length = vs.length ∧ ∀ item ∈ ts.zip vs, Matches s item.1 item.2

def check (s : State) : ArenaTrace.Groups → List (List Target) → List (List Sample) → Bool
  | [], [], [] => true
  | call :: calls, ts :: later, vs :: more =>
    match run s call with
    | none => false
    | some next => decide (Snapshot next ts vs) && check next calls later more
  | _, _, _ => false

variable {s : State} {t : Target} {v : Sample}

-- The 24-byte field is itself inside a live entry allocation.
theorem cell (ok : Good s) (matchField : Matches s t v) :
    ∃ b ∈ s.live, b.serial = t.bucket ∧ ArenaLifetime.access s b t.offset 24 = some v.1 ∧
      v.1 + 24 ≤ 2^64 := by
  obtain ⟨b, mem, id, room, addr⟩ := matchField.1
  have within := (ok.checked b mem).1.2.2.2
  exact ⟨b, mem, id, by simp [ArenaLifetime.access, mem, room, addr], by omega⟩

-- Recover the actual pointer, length and capacity words. The identity
-- lookup is essential when two payloads have the same length.
theorem words (ok : Good s) (matchField : Matches s t v) (owned : t.owner ≠ 0) :
    ∃ b ∈ s.live, b.serial = t.owner ∧ v.2 % 2^64 = b.base ∧
      v.2 / 2^64 % 2^64 = b.size ∧ v.2 / 2^128 = b.size ∧
      (PayloadFixture.bank t.owner).map List.length = some b.size ∧
      ArenaLifetime.access s b 0 b.size = some b.base := by
  have data := matchField.2
  rw [Referent, if_neg owned] at data
  obtain ⟨b, mem, id, eq, width⟩ := data
  obtain ⟨pos, _, nonempty, limit⟩ := (ok.checked b mem).1
  unfold packed at eq
  refine ⟨b, mem, id, ?_, ?_, ?_, width, ?_⟩
  · rw [eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  · rw [eq, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (by omega),
        Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  · omega
  · simp [ArenaLifetime.access, mem, nonempty]

theorem reached {calls : ArenaTrace.Groups} {ts : List (List Target)} {vs : List (List Sample)}
    (ok : Good s) (accepted : check s calls ts vs = true)
    {i : Nat} {targets : List Target} (atRow : ts[i]? = some targets) :
    ∃ mid values, run s (calls.take (i+1)).flatten = some mid ∧ Good mid ∧
      vs[i]? = some values ∧ Snapshot mid targets values := by
  induction calls generalizing s i ts vs with
  | nil =>
    cases ts <;> cases vs <;> simp [check] at accepted atRow
  | cons call calls ih =>
    cases ts with
    | nil => simp at atRow
    | cons row rows =>
      cases vs with
      | nil => simp [check] at accepted
      | cons vals rest =>
        cases ran : run s call with
        | none => simp [check, ran] at accepted
        | some next =>
          simp only [check, ran, Bool.and_eq_true, decide_eq_true_eq] at accepted
          have valid := Arena.safe ok ran
          cases i with
          | zero =>
            have eq : row = targets := Option.some.inj atRow
            subst targets
            refine ⟨next, vals, ?_, valid, rfl, accepted.1⟩
            simpa using ran
          | succ i =>
            obtain ⟨mid, values, prefixRun, good, observed, matchesHere⟩ :=
              ih valid accepted.2 (i := i) atRow
            refine ⟨mid, values, ?_, good, observed, matchesHere⟩
            rw [List.take_succ_cons, List.flatten_cons, Arena.append, ran, Option.bind_some, prefixRun]

run_cmd do
  checkNativeProofAxioms ``counts
  checkNativeProofAxioms ``cell
  checkNativeProofAxioms ``words
  checkNativeProofAxioms ``reached

end NativeProof.ArenaFields
