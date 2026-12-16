import ArenaBytes
import ArenaPlan

/-!
Keep the event boundaries at each call. The expected sizes come from
the arguments and Core requests. Compare each free with the existing
ordered lifetime ledger. The address checker also consults the live
allocation to check its base and extent at that instant.
-/
namespace NativeProof.ArenaTrace
open Arena (Event State run empty)

inductive Action where
  | grant (identity size : Nat)
  | free (identity : Nat)
  deriving DecidableEq

def action : Event → Action
  | .grant b => .grant b.serial b.size
  | .free b => .free b.serial

def plan : List (List Action) :=
  List.zipWith (fun incoming released =>
    incoming.map (fun p => Action.grant p.1 p.2) ++ released.map Action.free)
    ArenaPlan.grants PayloadLedger.drops

def exits := PayloadLedger.captured.map (List.map Action.free)

abbrev Groups := List (List Event)

def closes (s : State) (es : List Event) : Bool :=
  match run s es with
  | some t => t.live.isEmpty
  | none => false

-- Replay the calls once. At each stop check a separate destructor
-- starting at that state, then continue from the original state.
def check (s : State) : Groups → Groups → Bool
  | [], [stop] => closes s stop
  | call :: calls, stop :: stops =>
    closes s stop && match run s call with
      | some mid => check mid calls stops
      | none => false
  | _, _ => false

variable {s : State} {calls stops : Groups}

theorem finished {es : List Event} (ok : closes s es = true) :
    ∃ n, run s es = some ⟨n, []⟩ := by
  cases result : run s es with
  | none => simp [closes, result] at ok
  | some t =>
    obtain ⟨n, live⟩ := t
    cases live with
    | nil => exact ⟨n, rfl⟩
    | cons => simp [closes, result] at ok

theorem stopping (ok : check s calls stops = true) (k : Nat) (le : k ≤ calls.length) :
    ∃ stop n, stops[k]? = some stop ∧ run s ((calls.take k).flatten ++ stop) = some ⟨n, []⟩ := by
  induction calls generalizing s stops k with
  | nil =>
    cases stops with
    | nil => simp [check] at ok
    | cons stop stops =>
      cases stops with
      | nil =>
        have zero : k = 0 := Nat.eq_zero_of_le_zero le
        subst k
        obtain ⟨n, done⟩ := finished (s := s) (es := stop) ok
        exact ⟨stop, n, rfl, done⟩
      | cons => simp [check] at ok
  | cons call calls ih =>
    cases stops with
    | nil => simp [check] at ok
    | cons stop stops =>
      rw [check, Bool.and_eq_true] at ok
      cases k with
      | zero =>
        obtain ⟨n, done⟩ := finished ok.1
        exact ⟨stop, n, rfl, done⟩
      | succ k =>
        cases called : run s call with
        | none => simp [called] at ok
        | some mid =>
          have tail : check mid calls stops = true := by simpa only [called] using ok.2
          obtain ⟨last, n, atStop, done⟩ := ih tail k (Nat.le_of_succ_le_succ le)
          refine ⟨last, n, atStop, ?_⟩
          rw [List.take_succ_cons, List.flatten_cons, List.append_assoc, Arena.append,
            called, Option.bind_some, done]

def Signature (calls stops : Groups) :=
  calls.map (List.map action) = plan ∧ stops.map (List.map action) = exits

theorem signatures (ok : Signature calls stops) {k : Nat} {stop : List Event}
    (atStop : stops[k]? = some stop) :
    (calls.take k).map (List.map action) = plan.take k ∧
    exits[k]? = some (stop.map action) := by
  obtain ⟨first, second⟩ := ok
  rw [← first, ← second, List.getElem?_map, atStop, Option.map_some, List.map_take]
  exact ⟨rfl, rfl⟩

-- Raw address captures are local to one process. Check the original
-- call groups and the full cleanup independently of normalization.
def full (calls : Groups) (stop : List Event) : Prop :=
  calls.map (List.map action) = plan ∧ exits[35]? = some (stop.map action) ∧
    run empty (calls.flatten ++ stop) = some ⟨50, []⟩

theorem full_bytes {stop : List Event} (ok : full calls stop) :
    ArenaBytes.allowed ArenaBytes.blank (calls.flatten ++ stop) ∧
    (calls.flatten ++ stop).foldl ArenaBytes.applyEvent ArenaBytes.blank = ArenaBytes.blank :=
  ArenaBytes.closed ok.2.2

run_cmd do
  checkNativeProofAxioms ``finished
  checkNativeProofAxioms ``stopping
  checkNativeProofAxioms ``signatures
  checkNativeProofAxioms ``full_bytes

end NativeProof.ArenaTrace
