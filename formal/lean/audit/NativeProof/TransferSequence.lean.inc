import TransferExecution
import TransferFits

/-!
All initialized descriptor cells, including a spare tail after removal,
stay within live bucket allocations at grid offsets of 24 bytes. The
schedule, addresses and modeled effects all refer to the same history.
-/
namespace NativeProof.TransferSequence
open Arena (State Event Good run empty)
open ArenaTrace (Groups)
open TransferPlan (Op plan)
open TransferTrace (Row point walk)
open TransferImage (Heap localResult call effect expire)
open TransferRange (Sample Safe)
open TransferFits (Fits)

def legal (op : Op) :=
  decide (op.dstOff % 24 = 0 ∧ ((op.kind == 3 || op.kind == 5) = false → op.dst ≠ 0))

theorem grid : plan.flatten.all legal = true := by decide +kernel

variable {s t initial : State} {h last : Heap} {a : Sample} {op : Op}
  {clock : Nat} {es : List Event} {data : List Sample} {ops : List Op}

theorem preserved (fits : Fits s h) (ok : legal op = true) (valid : Safe s op a)
    (done : effect h a = some last) : Fits s last := by
  have bounds := valid.checked.2.2.2.2.2.1
  obtain ⟨gridOff, bucket⟩ := of_decide_eq_true ok
  unfold effect at done
  split at done
  · rename_i good
    cases Option.some.inj done
    split
    · exact fits
    · rename_i store
      have flag : localResult a = false := Bool.eq_false_iff.mpr store
      unfold localResult at flag
      rw [valid.checked.1] at flag
      have address := bounds.2.2.2.2
      rw [if_neg (bucket flag)] at address
      obtain ⟨b, live, _, start, room⟩ := address
      have width := good.2.1
      refine TransferFits.placed (i := op.dstOff / 24) fits live ?_ ?_
      · omega
      · rw [good.1]
        omega
  · contradiction

-- Bind the actual intermediate heap on both sides of every operation.
def Batch (s : State) (h : Heap) (clock : Nat) (es : List Event) :
    List Op → List Sample → State → Heap → Prop
  | [], [], t, last =>
    run s es = some t ∧ es.foldl expire h = last ∧ Fits t last
  | op :: rest, a :: samples, t, last =>
    let prefixEvents := es.take (a.tick-clock)
    let old := prefixEvents.foldl expire h
    ∃ mid next, clock ≤ a.tick ∧ run s prefixEvents = some mid ∧ Good mid ∧
      Fits mid old ∧ Safe mid op a ∧ effect old a = some next ∧ Fits mid next ∧
      Batch mid next a.tick (es.drop (a.tick-clock)) rest samples t last
  | _, _, _, _ => False

theorem batch (ok : Good initial) (past : run initial (es.take clock) = some s)
    (finish : run initial es = some t) (fits : Fits s h)
    (checked : Row initial es ops data) (legalOps : ops.all legal = true)
    (done : call h clock (es.drop clock) data = some last) :
    Batch s h clock (es.drop clock) ops data t last := by
  induction ops generalizing data s h clock with
  | nil =>
    cases data with
    | cons => cases checked.1
    | nil =>
      have tail : run s (es.drop clock) = some t := by
        rw [← List.take_append_drop clock es, Arena.append, past, Option.bind_some] at finish
        exact finish
      rw [call, Option.some.injEq] at done
      subst last
      exact ⟨tail, rfl, TransferFits.events (Arena.safe ok past) fits tail⟩
  | cons op ops ih =>
    cases data with
    | nil => cases checked.1
    | cons a data =>
      obtain ⟨length, pairs⟩ := checked
      rw [List.zip_cons_cons] at pairs
      have here : point initial es op a = true := pairs (op,a) (List.mem_cons_self ..)
      cases cur : run initial (es.take op.tick) with
      | none => simp [point, cur] at here
      | some mid =>
        simp only [point, cur, Bool.and_eq_true] at here
        have good := Arena.safe ok cur
        have valid := TransferRange.safe good here.2
        rw [call] at done
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at done
        obtain ⟨_, guardOK, next, changed, later⟩ := done
        have le : clock ≤ a.tick := by
          by_cases cond : clock ≤ a.tick
          · exact cond
          have bad := cond
          simp [guard, bad] at guardOK
        rw [← valid.checked.2.1] at cur
        have cut : run s ((es.drop clock).take (a.tick-clock)) = some mid := by
          have eq := cur
          rw [← Nat.add_sub_of_le le, List.take_add, Arena.append, past, Option.bind_some] at eq
          exact eq
        have before := TransferFits.events (Arena.safe ok past) fits cut
        rw [List.all_cons, Bool.and_eq_true] at legalOps
        have after := preserved before legalOps.1 valid changed
        refine ⟨mid, next, le, cut, good, before, valid, changed, after, ?_⟩
        rw [List.drop_drop, Nat.add_sub_of_le le] at later ⊢
        exact ih cur after ⟨Nat.succ.inj length,
          fun _ mem => pairs _ (List.mem_cons_of_mem _ mem)⟩ legalOps.2 later

def Series (s : State) (h : Heap) :
    Groups → List (List Op) → List (List Sample) → List Heap → Prop
  | [], [], [], [] => True
  | es :: calls, ops :: rest, data :: traces, next :: history =>
    ∃ t, run s es = some t ∧ Good t ∧ Fits t next ∧
      Batch s h 0 es ops data t next ∧ Series t next calls rest traces history
  | _, _, _, _ => False

private theorem endFits (ran : Batch s h clock es ops data t last) : Fits t last := by
  induction ops generalizing s h clock es data with
  | nil => cases data with
    | nil => exact ran.2.2
    | cons => contradiction
  | cons op ops ih =>
    cases data with
    | nil => contradiction
    | cons a data =>
      obtain ⟨_, _, _, _, _, _, _, _, _, tail⟩ := ran
      exact ih tail

theorem series {calls : Groups} {schedule : List (List Op)}
    {traces : List (List Sample)} {history : List Heap}
    (ok : Good s) (fits : Fits s h) (tested : walk s calls schedule traces = true)
    (valid : schedule.flatten.all legal = true)
    (done : TransferImage.run h calls traces = some (last,history)) :
    Series s h calls schedule traces history := by
  induction calls generalizing s h traces schedule history with
  | nil =>
    cases traces <;> cases schedule <;> simp_all [walk, TransferImage.run, Series]
  | cons es cs ih =>
    cases schedule with
    | nil => simp [walk] at tested
    | cons ops rest =>
      cases traces with
      | nil => simp [walk] at tested
      | cons data traces =>
        cases ran : run s es with
        | none => simp [walk, ran] at tested
        | some t =>
          simp only [walk, ran, Bool.and_eq_true, decide_eq_true_eq] at tested
          simp only [TransferImage.run, Option.bind_eq_bind, Option.bind_eq_some_iff,
            Option.pure_def, Option.some.injEq] at done
          obtain ⟨next, step, ⟨final, tail⟩, more, eq⟩ := done
          cases eq
          rw [List.flatten_cons, List.all_append, Bool.and_eq_true] at valid
          have row := batch (clock := 0) (last := next) ok (by simp [Arena.run]) ran fits tested.1 valid.1
            (by simpa only [List.drop_zero] using step)
          rw [List.drop_zero] at row
          have endGood := Arena.safe ok ran
          have after := endFits row
          exact ⟨t, ran, endGood, after, row, ih endGood after tested.2 valid.2 more⟩

run_cmd do
  checkNativeProofAxioms ``grid
  checkNativeProofAxioms ``preserved
  checkNativeProofAxioms ``batch
  checkNativeProofAxioms ``series

end NativeProof.TransferSequence
