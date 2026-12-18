import LocalPhase
import LocalWindows
import LocalClock

/-!
Recover the unique sequence of lookup tags and call events from the
two projections. Match the predicate run, cursor, clock, conditions
and transfer windows at that same input index.
-/
namespace NativeProof.LocalSequence
open LocalPhase (Phase Wire slots events join clean)
open LocalTimeline (Line Rows schedule direct)
open LocalSwap (pairs flipped)

private theorem tailOnly (ms : Line) (n : Nat) :
    slots n (ms.map Sum.inr) = [] ∧ events (ms.map Sum.inr) = ms := by
  induction ms generalizing n with
  | nil => exact ⟨rfl,rfl⟩
  | cons m ms ih =>
    exact ⟨(ih (n+1)).1, congrArg (m :: ·) (ih n).2⟩

theorem recover {ps : Phase} (pureTags : clean ps = true) (ms : Line) :
    slots 0 (join ps ms) = ps ∧ events (join ps ms) = ms := by
  induction ps with
  | nil => exact tailOnly ms 0
  | cons p ps ih =>
    obtain ⟨n,e⟩ := p
    simp only [clean, List.all_cons, Bool.and_eq_true, beq_iff_eq] at pureTags
    obtain ⟨rfl,rest⟩ := pureTags
    obtain ⟨left,right⟩ := ih rest
    exact ⟨congrArg ((0,e) :: ·) left, right⟩

def Unique (ps : Phase) (ms : Line) :=
  ∃ w : Wire, slots 0 w = ps ∧ events w = ms ∧
    ∀ v : Wire, slots 0 v = ps → events v = ms → v = w

theorem unique {ps : Phase} (pureTags : clean ps = true) (ms : Line) : Unique ps ms := by
  obtain ⟨s,e⟩ := recover pureTags ms
  refine ⟨_,s,e,?_⟩
  intro v placed seen
  exact (LocalPhase.before v (by rw [placed]; exact pureTags)).trans (by rw [placed, seen])

def Captured (index : Nat) (ps : Phase) (ms : Line) (tests : List LocalEvaluation.Event) :=
  ∃ t i o r, LocalLookupPlan.states[index]? = some t ∧ TableReplay.inputs[index]? = some i ∧
    LocalCaller.plan[index]? = some o ∧ LocalPlan.plan[index]? = some r ∧
    o = LocalCaller.lookup t i ∧
    LocalEvaluation.walk LocalPredicate.guardExpr i.key 0 (t.buckets (LocalCaller.selected i)) =
      some (o.stop, tests) ∧
    o.index = SearchRead.find (t.buckets (LocalCaller.selected i)) i.key ∧
    ps = (LocalPredicateOrder.line (index+1) r.start o).map (fun p => (0,r.start,LocalPhase.tag p)) ∧
    ms = LocalTimeline.call r o ∧ LocalClock.valid r.start ms = true ∧
    LocalWindows.walk none ms = true ∧ Unique ps ms

def Verified (tags : LocalPhase.Rows) (rows : Rows) (results : LocalEvaluation.Rows) :=
  ∀ i : Nat, i < 35 → ∃ ps ms tests,
    tags[i]? = some ps ∧ rows[i]? = some ms ∧ results[i]? = some tests ∧ Captured i ps ms tests

theorem verify {tags : LocalPhase.Rows} {rows : Rows} {results : LocalEvaluation.Rows}
    (phases : tags = LocalPhase.expected) (full : rows = schedule)
    (atoms : LocalEvaluation.Verified results) : Verified tags rows results := by
  subst rows tags
  intro n lt
  obtain ⟨t,i,o,tests,old,arg,planned,lookup,recorded,ran,hit,_⟩ := atoms.2 n lt
  have inPlan : n < LocalPlan.plan.length := by rwa [LocalPlan.totals.1]
  have row := List.getElem?_eq_getElem inPlan
  let r := LocalPlan.plan[n]
  let ps := (LocalPredicateOrder.line (n+1) r.start o).map (fun p => (0,r.start,LocalPhase.tag p))
  let ms := LocalTimeline.call r o
  have inside : n < direct.length := by rwa [LocalTimeline.counts.1]
  have indexed : direct[n]? = some ms := by rw [direct, List.getElem?_zipWith, row, planned]
  have atRow : schedule[n]? = some ms := by rw [schedule, List.getElem?_append_left inside, indexed]
  have pair : (LocalCaller.plan.zip LocalPlan.plan)[n]? = some (o,r) :=
    List.getElem?_zip_eq_some.mpr ⟨planned,row⟩
  have marked : LocalPhase.expected[n]? = some ps := by
    rw [LocalPhase.expected, List.getElem?_map, List.getElem?_zipIdx, pair, Nat.zero_add]
    rfl
  have starts : LocalClock.starts[n]? = some r.start := by
    have bound : n < (LocalPlan.plan.map LocalPlan.Row.start).length := by rwa [List.length_map]
    rw [LocalClock.starts, List.getElem?_append_left bound, List.getElem?_map, row]
    rfl
  have batch : (LocalClock.starts.zip schedule)[n]? = some (r.start,ms) :=
    List.getElem?_zip_eq_some.mpr ⟨starts,atRow⟩
  have clock : LocalClock.valid r.start ms = true :=
    List.all_eq_true.mp LocalClock.clock.2.1 _ (List.mem_of_getElem? batch)
  have clear := List.all_eq_true.mp LocalPhase.coverage.2.2.1 _ (List.mem_of_getElem? marked)
  have windows := List.all_eq_true.mp LocalWindows.checked _ (List.mem_of_getElem? indexed)
  exact ⟨ps,ms,tests,marked,atRow,recorded,t,i,o,r,old,arg,planned,row,lookup,ran,hit,
    rfl,rfl,clock,windows,unique clear ms⟩

theorem reject {rows : Rows} (full : rows = schedule) {i j : Nat} {ms : Line}
    {a b : LocalTimeline.Mark} (recorded : rows[i]? = some ms)
    (swap : ((a,b),j) ∈ pairs ms) : rows.set i (flipped ms a b j) ≠ schedule := by
  intro same
  have lt := (List.getElem?_eq_some_iff.mp recorded).choose
  have h := congrArg (fun xs => xs[i]?) (same.trans full.symm)
  simp only [List.getElem?_set_self lt, recorded, Option.some.injEq] at h
  exact (LocalSwap.witnessed swap).1.1 h.symm

run_cmd do
  checkNativeProofAxioms ``recover
  checkNativeProofAxioms ``unique
  checkNativeProofAxioms ``verify
  checkNativeProofAxioms ``reject

end NativeProof.LocalSequence
