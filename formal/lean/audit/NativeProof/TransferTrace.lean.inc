import TransferRange
import ReleaseSite

/-!
A transfer's event index cuts the original call, before advancing to
the next grant or free. Both source and destination are checked in
that single state. A copy on growth must see the old and new buffers
together. The subsequent append takes place after the old one is freed.
-/
namespace NativeProof.TransferTrace
open Arena (State Event Good empty run)
open ArenaTrace (Groups)
open TransferPlan (Op plan)
open TransferRange (Sample Safe test)
open ArenaBytes (Represents blank applyEvent)

def point (s : State) (es : List Event) (op : Op) (a : Sample) : Bool :=
  decide (op.tick ≤ es.length) &&
  match run s (es.take op.tick) with
  | none => false
  | some mid => test mid op a

abbrev Row (s : State) (es : List Event) (ops : List Op) (data : List Sample) :=
  ops.length = data.length ∧
  ∀ z ∈ ops.zip data, point s es z.1 z.2 = true

def walk (s : State) : Groups → List (List Op) → List (List Sample) → Bool
  | [], [], [] => true
  | es :: calls, ops :: schedule, data :: samples =>
    decide (Row s es ops data) &&
    match run s es with
    | none => false
    | some next => walk next calls schedule samples
  | _, _, _ => false

def check (calls : Groups) (samples : List (List Sample)) :=
  walk empty calls plan samples

variable {s : State} {es : List Event} {ops : List Op} {data : List Sample}
  {calls : Groups} {schedule : List (List Op)} {samples : List (List Sample)}
  {i k : Nat} {op : Op} {a : Sample}

theorem counts (done : walk s calls schedule samples = true) :
    samples.map List.length = schedule.map List.length := by
  induction calls generalizing s samples schedule with
  | nil => cases samples <;> cases schedule <;> simp_all [walk]
  | cons es cs ih =>
    cases schedule with
    | nil => simp [walk] at done
    | cons ops rest =>
      cases samples with
      | nil => simp [walk] at done
      | cons data tail =>
        cases ran : run s es with
        | none => simp [walk, ran] at done
        | some next =>
          simp only [walk, ran, Bool.and_eq_true, decide_eq_true_eq] at done
          rw [List.map_cons, List.map_cons, done.1.1, ih done.2]

theorem atCall (ok : Good s) (done : walk s calls schedule samples = true)
    (row : schedule[i]? = some ops) :
    ∃ es data mid, calls[i]? = some es ∧ samples[i]? = some data ∧
      run s (calls.take i).flatten = some mid ∧ Good mid ∧ Row mid es ops data := by
  induction calls generalizing s schedule samples i with
  | nil => cases schedule <;> cases samples <;> simp_all [walk]
  | cons es cs ih =>
    cases schedule with
    | nil => simp at row
    | cons os rest =>
      cases samples with
      | nil => simp [walk] at done
      | cons ds tail =>
        cases ran : run s es with
        | none => simp [walk, ran] at done
        | some next =>
          simp only [walk, ran, Bool.and_eq_true, decide_eq_true_eq] at done
          cases i with
          | zero =>
            cases Option.some.inj row
            exact ⟨es, ds, s, rfl, rfl, rfl, ok, done.1⟩
          | succ i =>
            obtain ⟨events, fields, mid, ce, se, before, good, same⟩ :=
              ih (Arena.safe ok ran) done.2 row
            refine ⟨events, fields, mid, ce, se, ?_, good, same⟩
            rw [List.take_succ_cons, List.flatten_cons, Arena.append, ran, Option.bind_some, before]

theorem paired (valid : Row s es ops data) (pos : ops[k]? = some op) :
    ∃ a, data[k]? = some a ∧ point s es op a = true := by
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp pos
  have enough : k < data.length := valid.1 ▸ lt
  have both : k < (ops.zip data).length := by rw [List.length_zip]; omega
  have same := valid.2 _ (List.getElem_mem both)
  rw [List.getElem_zip, eq] at same
  exact ⟨_, List.getElem?_eq_getElem enough, same⟩

def historyTo (calls : Groups) (i : Nat) (es : List Event) (n : Nat) :=
  (calls.take i).flatten ++ es.take n

structure Reached (calls : Groups) (i : Nat) (es : List Event) (op : Op) (a : Sample)
    (mid : State) : Prop where
  bound : a.tick ≤ es.length
  ran : run empty (historyTo calls i es a.tick) = some mid
  good : Good mid
  bytes : Represents ((historyTo calls i es a.tick).foldl applyEvent blank) mid
  safe : Safe mid op a

theorem reached (done : check calls samples = true)
    (row : plan[i]? = some ops) (pos : ops[k]? = some op) :
    ∃ es data a mid, calls[i]? = some es ∧ samples[i]? = some data ∧
      data[k]? = some a ∧ Reached calls i es op a mid := by
  obtain ⟨events, fields, before, he, hf, past, good, valid⟩ :=
    atCall Arena.initial done row
  obtain ⟨a, atSample, checked⟩ := paired valid pos
  cases step : run before (events.take op.tick) with
  | none => simp [point, step] at checked
  | some mid =>
    simp only [point, step, Bool.and_eq_true, decide_eq_true_eq] at checked
    have ok := Arena.safe good step
    have safe := TransferRange.safe ok checked.2
    have ticks := safe.checked.2.1
    have ran : run empty (historyTo calls i events a.tick) = some mid := by
      rw [historyTo, ticks, Arena.append, past, Option.bind_some, step]
    refine ⟨events, fields, a, mid, he, hf, atSample, ticks.symm ▸ checked.1,
      ran, ok, ?_, safe⟩
    exact (ArenaBytes.simulate Arena.initial (h := blank) (by simp [Represents, blank, empty]) ran).2

structure Verified (calls : Groups) (samples : List (List Sample)) : Prop where
  groups : samples.length = 35
  total : samples.flatten.length = 45
  each : ∀ (i k : Nat) (ops : List Op) (op : Op), plan[i]? = some ops → ops[k]? = some op →
    ∃ es data a mid, calls[i]? = some es ∧ samples[i]? = some data ∧
      data[k]? = some a ∧ Reached calls i es op a mid

theorem verify (done : check calls samples = true) : Verified calls samples := by
  have h := counts (schedule := plan) done
  refine ⟨?_, ?_, fun _ _ _ _ row selected => reached done row selected⟩
  · have len := congrArg List.length h
    simpa only [List.length_map, TransferPlan.totals.1] using len
  · rw [List.length_flatten, h, ← List.length_flatten, TransferPlan.totals.2.1]

run_cmd do
  checkNativeProofAxioms ``counts
  checkNativeProofAxioms ``atCall
  checkNativeProofAxioms ``paired
  checkNativeProofAxioms ``reached
  checkNativeProofAxioms ``verify

end NativeProof.TransferTrace
