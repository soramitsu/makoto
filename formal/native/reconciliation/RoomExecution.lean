import RoomIteration
import RoomBridge

/-!
Follow the linked program from entry to a unique return. A live head
includes the actual branch taken at entry. The headroom test is never
repeated on a partially updated record.
-/
namespace NiuePay.A64.Room
open NiuePay.Batch
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem notFull {x : Word} {n : Nat}
    (endWithin : x.toNat + n ≤ top.toNat) (positive : 0 < n) : x ≠ top := by
  intro equal
  subst x
  omega

/-- The two decoded iterations differ exactly at overflow tests whose
outcomes are known whenever a fast head is reached. The payment fee
instruction uses scheduled, because the path has established s = c. -/
theorem sameTrees (n : Lengths) (i : Word) (t : Totals) (r : Row)
    (lt : i.toNat < n.kind.toNat)
    (room : Headroom t (n.kind.toNat - i.toNat)) :
    fastTree n i t r = slowTree n i t r := by
  have pos := Nat.sub_pos_of_lt lt
  obtain ⟨m, sh, ch, wh, p, qh, ph⟩ := room
  have sf : fits t.sh t.sl r.s := .inr (notFull sh pos)
  have cf : fits t.ch t.cl r.c := .inr (notFull ch pos)
  have wf : fits t.wh t.wl r.w := .inr (notFull wh pos)
  have qf : fits t.qh t.ql r.n := .inr (notFull qh pos)
  have pf : fits t.ph t.pl r.s := .inr (notFull ph pos)
  simp only [fastTree, slowTree, fullTest, highFits, notFull m pos, notFull p pos,
    sf, cf, wf, qf, pf, if_false, if_true]

theorem slowCorrect (n : Lengths) (i : Word) (t : Totals) (r : Row) :
    slowTree n i t r = referenceIteration step n i t r := by
  change payAdvance n i t r = _
  rw [payAdvanceEq, iterationCorrect]

private def ofCut : Cut → RoomPhase
  | .done out => .returned out
  | .loop fast i t => .head fast i t

private def keep (fast : Bool) : Phase Totals → RoomPhase
  | .entry => .entry
  | .returned out => .returned out
  | .head i t => .head fast i t

def machine (n : Lengths) (caller : Totals) (read : Word → Totals → Option Row) :
    Machine Totals RoomPhase where
  next
    | .entry => (entry n caller).map ofCut
    | .head fast i t => (read i t).bind fun r =>
        (iteration fast n i t r).map fun e => keep fast e.phase
    | .returned _ => none
  head h i t := ∃ fast, h = .head fast i t
  observe
    | .returned out => some out
    | _ => none

def linked (n : Lengths) (caller : Totals) (rows : List Row) :=
  machine n caller fun i _ => rows[i.toNat]?

variable {n : Lengths} {caller : Totals} {rows : List Row} {a b : Phase Totals}

private theorem start :
    (entry n caller).map ofCut =
      some (keep (decide (hasRoom caller n.kind)) (referenceEntry n caller).phase) := by
  rw [selector]
  unfold referenceEntry
  by_cases valid : n.valid <;> by_cases empty : n.kind = 0 <;>
    by_cases capacity : hasRoom caller n.kind <;>
    simp only [valid, empty, capacity, if_true, if_false, decide_true, decide_false,
      Option.map_some, ofCut, keep, Exit.phase]

private theorem follow
    (reached : a = .entry ∨ (roomLoop step n caller rows).path .entry a)
    (edge : (roomLoop step n caller rows).next a = some b) :
    let fast := decide (hasRoom caller n.kind)
    (linked n caller rows).next (keep fast a) = some (keep fast b) := by
  dsimp only
  cases a with
  | returned => cases edge
  | entry =>
    change some (referenceEntry n caller).phase = some b at edge
    rw [← Option.some.inj edge]
    exact start (n := n) (caller := caller)
  | head i t =>
    have path := reached.resolve_left (by simp)
    obtain ⟨_, lt, space⟩ := roomReached path
    cases read : rows[i.toNat]? with
    | none => simp [roomLoop, batchMachine, read] at edge
    | some r =>
      simp only [roomLoop, batchMachine, read, Option.map_some, Option.some.injEq] at edge
      rw [← edge]
      simp only [keep, linked, machine, read, Option.bind_some]
      by_cases h : hasRoom caller n.kind
      · simp only [h, decide_true, liftedFast, sameTrees n i t r lt (space h),
          slowCorrect, Option.map_some]
      · simp only [h, decide_false, liftedSlow, slowCorrect, Option.map_some]

private theorem followPath (path : (roomLoop step n caller rows).path .entry b) :
    (linked n caller rows).path .entry (keep (decide (hasRoom caller n.kind)) b) := by
  induction path with
  | single edge =>
    have next := follow (n := n) (caller := caller) (rows := rows) (a := .entry) (.inl rfl) edge
    exact .single next
  | tail prior edge ih =>
    have next := follow (n := n) (caller := caller) (rows := rows) (.inr prior) edge
    exact .tail ih next

/-- Malformed lengths, success, and every possible prefix and refusal are covered.
Neither a decoding fault nor a stuck state counts as a return. -/
theorem execution (n : Lengths) (caller : Totals) (rows : List Row)
    (size : n.valid → rows.length = n.kind.toNat) :
    ∃ out, BatchPost n caller rows out ∧
      (roomCoreMachine n caller rows).returns .entry out ∧
      (linked n caller rows).returns .entry out ∧
      ∀ other, (roomCoreMachine n caller rows).returns .entry other ∨
        (linked n caller rows).returns .entry other → out = other := by
  obtain ⟨out, post, core, _, previous⟩ := roomAgreement n caller rows size
  have checked := (previous (decodedMachine linkedBytes) (by simp)).1
  rw [← checkedLoop] at checked
  have run : (linked n caller rows).returns .entry out := by
    obtain ⟨last, path, _, seen⟩ := checked
    cases last with
    | returned x => exact ⟨.returned x, followPath path, rfl, seen⟩
    | _ => cases seen
  exact ⟨out, post, core, run, fun _ h => h.elim core.unique run.unique⟩

#print axioms sameTrees
#print axioms slowCorrect
#print axioms execution
end NiuePay.A64.Room
