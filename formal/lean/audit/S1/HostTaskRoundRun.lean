import HostTaskRoundIssue

/-! Compose any finite list of checked parent rounds. Every issued
    worker is still live, the previously issued slots are unchanged and
    the unused suffix remains empty throughout these parent selections. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open Tasks.Selection (fork readCell readCell_iff)
open Cycle (Stamp)
variable {m : Mutex.Machine} {r t u : Mutex.Table} {yes charge : Bool}
    {q w : Mutex.Start} {s : Stamp} {misses : Nat}

abbrev Schedule := List (Bool × Nat)
variable {ds : Schedule}

def ending (s : Stamp) : Schedule → Stamp
  | [] => s
  | (yes,misses)::ds => ending (s.next yes misses) ds

def grants (ds : Schedule) : Nat := (ds.filter (·.1)).length

def play (m : Mutex.Machine) (r : Mutex.Table) (s : Stamp) : Schedule → Option Mutex.Table
  | [] => if synchronized r s then some r else none
  | (yes,misses)::ds => (round m r s yes misses).bind fun t => play m t (s.next yes misses) ds

inductive Trace (m : Mutex.Machine) : Mutex.Table → Stamp → Schedule → Mutex.Table → Prop where
  | stop {r : Mutex.Table} {s : Stamp} (atCopy : synchronized r s = true) : Trace m r s [] r
  | step {r : Mutex.Table} {s : Stamp} {t u : Mutex.Table} {yes : Bool} {misses : Nat} {ds : Schedule} (first : Issued m r t s yes misses)
      (rest : Trace m t (s.next yes misses) ds u) : Trace m r s ((yes,misses)::ds) u

theorem played (ok : play m r s ds = some t) : Trace m r s ds t := by
  induction ds generalizing r s with
  | nil =>
    simp only [play] at ok
    split at ok <;> try contradiction
    cases ok
    exact .stop (by assumption)
  | cons head ds ih =>
    obtain ⟨choice,wait⟩ := head
    obtain ⟨z,first,rest⟩ := Option.bind_eq_some_iff.mp ok
    exact .step (issued first) (ih rest)

theorem Trace.endpoints (h : Trace m r s ds t) :
    synchronized r s = true ∧ synchronized t (ending s ds) = true ∧
    Tasks.Reachable m (.running r) (.running t) ∧ t.tasks.next = r.tasks.next + grants ds := by
  induction h with
  | stop hit => exact ⟨hit,hit,.refl,rfl⟩
  | @step a b c d yes misses xs first _ ih =>
    refine ⟨first.start,ih.2.1,Growth.append first.steps ih.2.2.1,?_⟩
    rw [ih.2.2.2,first.cursor]
    cases yes <;> simp [grants,List.filter] <;> omega

theorem Trace.before (h : Trace m r s ds t) (i : Nat) (ne : i ≠ 1) (old : i < r.tasks.next) :
    t.tasks.read i = r.tasks.read i := by
  induction h with
  | stop => rfl
  | step first _ ih =>
    have still := first.cursor
    split at still <;> exact (ih (by omega)).trans (first.kept i ne (Nat.ne_of_lt old))

theorem Trace.after (h : Trace m r s ds t) (i : Nat) (late : t.tasks.next ≤ i) :
    t.tasks.read i = r.tasks.read i := by
  induction h with
  | stop => rfl
  | @step a b c d yes misses xs first rest ih =>
    have fresh : 1 < a.tasks.next := by rw [(agrees first.start).2.1,Stamp.fresh];omega
    have count := rest.endpoints.2.2.2
    have atEnd := first.cursor
    rw [ih late]
    by_cases here : i = a.tasks.next
    · subst i
      cases yes
      · exact first.worker.choose_spec
      · simp at atEnd; omega
    split at atEnd <;> exact first.kept i (by omega) here

theorem Trace.created (h : Trace m r s ds t) (i : Nat)
    (low : r.tasks.next ≤ i) (hi : i < t.tasks.next) :
    ∃ c, t.tasks.read i = some (.live 14 c) := by
  induction h with
  | stop => omega
  | @step a b c d yes misses xs first rest ih =>
    have count := first.cursor
    cases yes
    · exact ih (by simpa [count] using low) hi
    simp at count
    by_cases here : i = a.tasks.next
    · subst i
      have fresh : 1 < a.tasks.next := by rw [(agrees first.start).2.1,Stamp.fresh];omega
      rw [rest.before _ (Nat.ne_of_gt fresh) (by omega)]
      exact first.worker
    exact ih (by omega) hi


#print axioms played
#print axioms Trace.endpoints
#print axioms Trace.before
#print axioms Trace.after
#print axioms Trace.created
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
