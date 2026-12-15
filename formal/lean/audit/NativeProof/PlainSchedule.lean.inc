import PlainHistory
import PlainTrace
import ArenaRecord

/-!
The allocator and table share a single order of events. Search starts
after the incoming descriptors are allocated. Between two searches,
execute the remaining events of the first call and just the input
grants of the second. The final state precedes table destruction.
-/
namespace NativeProof.PlainSchedule
open Arena (State Event Good run empty)
open ArenaTrace (Groups)
open PlainPlan (Row rows)
open PlainLayout (Resident)
open PlainHistory (Schedule)
open PayloadFixture (bank supply)
open PayloadReplay (recorded)
open TableReplay (Input inputs)
open PayloadPool (names)
open PayloadInput (args)

def head : List Row → Groups → List Event
  | r :: _, es :: _ => es.take r.purchases.length
  | _, _ => []

def slots (calls : Groups) (n : Nat) : State :=
  (run empty ((calls.take n).flatten ++ head (rows.drop n) (calls.drop n))).getD empty

-- Check each transition just once. Liveness at the end of a transition
-- rules out a release of that serial anywhere in the transition.
def inspect (n : Nat) (s : State) :
    List Input → List (List Nat) → List Row → Groups → Bool
  | [], [], [], [] => true
  | x :: xs, ps :: rest, r :: rs, es :: cs =>
    decide ((es.take r.purchases.length).map PlainTrace.charge = r.purchases.map some) &&
    decide (∀ p ∈ names (args x (supply n x)), Resident s bank p) &&
    match run s (es.drop r.purchases.length ++ head rs cs) with
    | none => false
    | some next =>
      decide (∀ p ∈ ps, Resident next bank p) && inspect (n+1) next xs rest rs cs
  | _, _, _, _ => false

def check (calls : Groups) : Bool :=
  decide (calls.length = rows.length) &&
  match run empty (head rows calls) with
  | none => false
  | some first => inspect 0 first inputs (recorded.payload_cleanup.drop 1) rows calls

variable {calls : Groups} {n : Nat} {s : State}

theorem same {r : Row} {es : List Event} {mid : State}
    (target : rows[n]? = some r) (atRow : calls[n]? = some es)
    (ran : run empty ((calls.take n).flatten ++ es.take r.purchases.length) = some mid) :
    slots calls n = mid := by
  obtain ⟨i, eq⟩ := List.getElem?_eq_some_iff.mp target
  obtain ⟨j, event⟩ := List.getElem?_eq_some_iff.mp atRow
  rw [slots, List.drop_eq_getElem_cons i, List.drop_eq_getElem_cons j, eq, event, head, ran]
  rfl

theorem last (done : check calls = true) (ran : run empty calls.flatten = some s) :
    slots calls rows.length = s := by
  rw [check, Bool.and_eq_true, decide_eq_true_eq] at done
  have endHere : head [] (calls.drop rows.length) = [] := by cases calls.drop rows.length <;> rfl
  rw [slots, List.take_of_length_le (Nat.le_of_eq done.1), List.drop_eq_nil_of_le (Nat.le_refl _),
    endHere, List.append_nil, ran]
  rfl

private theorem walk {xs : List Input} {keep : List (List Nat)} {rs : List Row} {cs : Groups}
    (left : rows.drop n = rs) (tail : calls.drop n = cs)
    (ran : run empty ((calls.take n).flatten ++ head rs cs) = some s)
    (test : inspect n s xs keep rs cs = true) :
    Schedule bank supply (slots calls) n xs keep := by
  induction xs generalizing n s keep rs cs with
  | nil =>
    cases keep with
    | nil => trivial
    | cons => simp [inspect] at test
  | cons x xs ih =>
    cases keep with
    | nil => simp [inspect] at test
    | cons ps rest =>
      cases rs with
      | nil => simp [inspect] at test
      | cons r rs =>
        cases cs with
        | nil => simp [inspect] at test
        | cons es cs =>
          cases step : run s (es.drop r.purchases.length ++ head rs cs) with
          | none => simp [inspect, step] at test
          | some next =>
            simp only [inspect, step, Bool.and_eq_true, decide_eq_true_eq] at test
            obtain ⟨⟨_, active⟩, kept, more⟩ := test
            have now : slots calls n = s := by rw [slots, left, tail, ran]; rfl
            have later : rows.drop (n+1) = rs := by rw [← List.drop_drop, left]; rfl
            have remaining : calls.drop (n+1) = cs := by rw [← List.drop_drop, tail]; rfl
            have future : run empty ((calls.take (n+1)).flatten ++ head rs cs) = some next := by
              rw [List.take_add, tail, show (es :: cs).take 1 = [es] from rfl,
                List.flatten_append, List.flatten_singleton]
              rw [head] at ran
              rw [← List.take_append_drop r.purchases.length es, ← List.append_assoc,
                List.append_assoc _ (es.drop r.purchases.length), Arena.append, ran,
                Option.bind_some, step]
            have there : slots calls (n+1) = next := by rw [slots, later, remaining, future]; rfl
            rw [Schedule, now, there]
            exact ⟨active, ⟨_, step, fun p hp =>
              PlainPreserve.retains (Arena.safe Arena.initial ran) step (kept p hp)⟩,
              ih later remaining future more⟩

theorem checked (done : check calls = true) :
    Good (slots calls 0) ∧
    Schedule bank supply (slots calls) 0 inputs (recorded.payload_cleanup.drop 1) := by
  cases first : run empty (head rows calls) with
  | none => simp [check, first] at done
  | some s =>
    simp only [check, first, Bool.and_eq_true] at done
    constructor
    · have start : slots calls 0 = s := by simp [slots, first]
      rw [start]
      exact Arena.safe Arena.initial first
    · exact walk (n := 0) (rs := rows) (cs := calls) (by simp) (by simp)
        (by simpa using first) done.2

theorem fixture : check ArenaRecord.calls = true := by decide +kernel

-- Move the release of the replaced value one call earlier. All
-- physical frees still match their original grants, but owner 12
-- must remain in the table through the end of call 15.
private def early :=
  let calls := ArenaRecord.calls
  let prev := calls[14]?.getD []
  let next := calls[15]?.getD []
  (calls.set 14 (prev ++ next.drop 2)).set 15 (next.take 2)

theorem timing :
    12 ∈ recorded.payload_cleanup[15]?.getD [] ∧
    run empty (early.flatten ++ ArenaRecord.finalDrops) = some ⟨50, []⟩ ∧
    check early = false := by decide +kernel

run_cmd do
  checkNativeProofAxioms ``same
  checkNativeProofAxioms ``last
  checkNativeProofAxioms ``checked
  checkNativeProofAxioms ``fixture
  checkNativeProofAxioms ``timing

end NativeProof.PlainSchedule
