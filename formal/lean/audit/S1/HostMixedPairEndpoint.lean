import HostMixedPairSuffix

/-! A retry is genuinely outside the selected setup. It remains a
    valid two-cell test case and fails the original driver for every
    active entry budget on the grant oracle. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC
set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option maxRecDepth 8192

namespace Startup.Offset
open HostReserve.VC.Package.Echo.Parent (root emptyObs)
open Tasks.Transport (Agrees action)
variable {p : Schema.Program} {f : Func} {bs : List UInt8} {b : Raw.Budget}
    {q u : Mutex.Start} {k n : Nat} {o : Heap.Oracle} {m d : Mutex.Machine}
    {a : HostBox.Request emptyObs} {s : Clock.Setup} {worker : Raw.Budget}

namespace Answers
variable {r : Mutex.Table} {o u : Heap.Oracle} {i tag : Nat} {w : Wrap}
    {start x z : PoolState emptyObs} {rest : Mutex.Machine}

namespace Prefix
variable {minimum slice extra : Nat} {base : Drivers} {pick : Profiles.Policy}

section
variable {x : Start}

theorem Checked.negative (h : Checked p a x)
    (miss : Growth.admission p x.parent = none)
    (room : 38 ≤ minimum) (pos : 0 < slice) (worker : Raw.Budget)
    (i : Nat) (u : Heap.Oracle) :
    let run := alternate p a minimum slice worker i u
    After run (Tasks.initial 10 x.initial) (JobSafe run) ↔ ¬Accepts a i u := by
  let run := alternate p a minimum slice worker i u
  refine (h.eitherPrefix (d := Clock.renew p a minimum slice worker)
    (worker := worker) (fun _ _ => rfl) room pos i u 1).trans ?_
  change (Accepts a i u → Duty run (advance run 1 x.table x.parent)) ↔ _
  rw [advance,h.invalid miss]
  exact Iff.rfl

theorem Checked.fails (h : Checked p a x)
    (miss : Growth.admission p x.parent = none)
    (room : 38 ≤ minimum) (pos : 0 < slice) (worker : Raw.Budget)
    (i : Nat) (n : Nat) :
    ¬Pending p a x minimum slice worker i n := by
  intro paid
  have selected := (h.pending room pos worker i n).mpr paid a.oracle
  exact (h.negative miss room pos worker i a.oracle).mp selected
    ⟨.inr h.granted.1,.inr h.granted.2⟩

#print axioms Checked.negative
#print axioms Checked.fails
end

/-! An exact obligation at the admission boundary. Absent a grant,
    the original service faults. A granted socket must fit the renewed
    clock and every qualifying allocator must retain a safe suffix. -/

section
variable {x : Start} {v : Mutex.Start}

theorem Checked.grant (h : Checked p a x) (depth : a.budget.depth = root.budget.depth)
    (hit : Growth.admission p x.parent = some v) (room : 38 ≤ minimum)
    (slice : Nat) (worker : Raw.Budget) (i : Nat) (u : Heap.Oracle) :
    let run := alternate p a minimum slice worker i u
    advance run 1 x.table x.parent =
      if v.ctrl.ticks ≤ max minimum (38+slice) then .running (x.table.resume 1 10 v)
      else .fault .limit := by
  let j := Clock.allowedUntil minimum slice x.parent
  let req := recap a j
  have eq : j = max minimum (38+slice) := by simp only [j,Clock.allowedUntil,h.ticks.2.2]
  have paid : 38 ≤ j := Nat.le_trans room (Clock.included x.parent minimum slice).1
  have permit : Clock.Admission p req x.parent v :=
    ⟨hit,depth,by rw [h.ticks.2.2];exact paid,by simp [make,h.clear.1],
      by simp [wrapper,h.clear.1],h.clear.2.1,h.clear.2.2⟩
  let m := Clock.renew p a minimum slice worker
  let run := alternate p a minimum slice worker i u
  have same : run.dispatch x.parent = m.dispatch x.parent := by
    simp [run,alternate,m,machine,driver,Constructor.fallback,make,wrapper,h.clear.1]
  change advance run 1 x.table x.parent = _
  rw [advance,same,← eq]
  by_cases fit : v.ctrl.ticks ≤ j
  · have go : m.dispatch x.parent = .next v := (permit.accepted fit worker).1
    rw [if_pos fit,go]
    rfl
  have fail : m.dispatch x.parent = .fault .limit :=
    (permit.refused (Nat.lt_of_not_le fit) worker).1
  rw [if_neg fit,fail]

def Admitted (p : Schema.Program) (a : HostBox.Request emptyObs) (x : Start)
    (minimum slice : Nat) (worker : Raw.Budget) (i : Nat) : Prop :=
  ∃ v, Growth.admission p x.parent = some v ∧ v.ctrl.ticks ≤ max minimum (38+slice) ∧
    ∀ u, Accepts a i u →
      let run := alternate p a minimum slice worker i u
      After run (.running (x.table.resume 1 10 v)) (JobSafe run)

theorem Checked.endpoint (h : Checked p a x) (depth : a.budget.depth = root.budget.depth)
    (room : 38 ≤ minimum) (pos : 0 < slice) (worker : Raw.Budget) (i : Nat) :
    Pending p a x minimum slice worker i 1 ↔ Admitted p a x minimum slice worker i := by
  constructor
  · intro safe
    cases hit : Growth.admission p x.parent with
    | none => exact False.elim (h.fails hit room pos worker i 1 safe)
    | some v =>
      have paid : v.ctrl.ticks ≤ max minimum (38+slice) := by
        by_cases fit : v.ctrl.ticks ≤ max minimum (38+slice)
        · exact fit
        have test := safe a.oracle ⟨.inr h.granted.1,.inr h.granted.2⟩
        dsimp only at test
        rw [h.grant depth hit room slice worker i a.oracle,if_neg fit] at test
        exact False.elim test
      refine ⟨v,hit,paid,?_⟩
      intro u good
      have test := safe u good
      dsimp only at test
      rw [h.grant depth hit room slice worker i u,if_pos paid] at test
      exact test
  rintro ⟨v,hit,paid,after⟩ u good
  dsimp only
  rw [h.grant depth hit room slice worker i u,if_pos paid]
  exact after u good

#print axioms Checked.grant
#print axioms Checked.endpoint
end

end Prefix
end Answers
end Startup.Offset
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
