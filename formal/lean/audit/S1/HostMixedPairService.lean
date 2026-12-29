import HostMixedPairStart

/-! Transfer all caller budgets and visible outcomes to the new
    service, stopping at tick 38. No hypothesis covers any later
    transition of the replacement driver. -/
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

theorem Checked.replaced (h : Checked p a x)
    (same : Below (Clock.renew p a minimum slice worker) d)
    (room : 38 ≤ minimum) (pos : 0 < slice) (i : Nat) (u : Heap.Oracle) (n : Nat) :
    let run := machine p (recap a i).budget u d
    advance run (n+6) (Clock.pool x.initial) x.initial =
      if (i ≤ 29 ∨ u a.next = true) ∧ (i ≤ 34 ∨ u (a.next+1) = true) then
        advance run n x.table x.parent else .exit (number 2 .U8) := by
  let run := machine p (recap a i).budget u d
  let t := Clock.installed (Clock.pool x.initial) ⟨.mutex,2,x.mu⟩ x.middle
  have one := same.compared (r := Clock.pool x.initial) (a := a) (kind := .mutex)
    h.first h.firstStage room (by rw [h.ticks.1];omega) pos u i (n+3)
  have two := same.compared (r := t) (a := a) (kind := .atomic)
    h.second h.secondStage room (by rw [h.ticks.2.1];omega) pos u i n
  dsimp only at one two ⊢
  rw [h.ticks.1,h.indices.1,h.granted.1] at one
  rw [h.ticks.2.1,h.indices.2,h.granted.2] at two
  change advance run (n+3) t x.middle =
    if i ≤ 34 ∨ u (a.next+1) = true then advance run n x.table x.parent
    else .exit (number 2 .U8) at two
  change advance run (n+6) (Clock.pool x.initial) x.initial =
    if i ≤ 29 ∨ u a.next = true then advance run (n+3) t x.middle
    else .exit (number 2 .U8) at one
  rw [one,two]
  by_cases first : i ≤ 29 ∨ u a.next = true
  · simp [first,run]
  simp [first]

theorem Checked.eitherPrefix (h : Checked p a x)
    (same : Below (Clock.renew p a minimum slice worker) d)
    (room : 38 ≤ minimum) (pos : 0 < slice) (i : Nat) (u : Heap.Oracle) (n : Nat) :
    let run := machine p (recap a i).budget u d
    After run (Tasks.initial 10 x.initial) (JobSafe run) ↔
      (Accepts a i u → Duty run (advance run n x.table x.parent)) := by
  dsimp only
  rw [residual _ _ (n+6),h.replaced same room pos i u n]
  unfold Accepts
  split <;> rename_i both
  · exact ⟨fun paid _ => paid,fun pay => pay both⟩
  exact ⟨fun _ got => False.elim (both got),fun _ => trivial⟩

theorem Checked.prefixIff (h : Checked p a x)
    (same : Below (Clock.renew p a minimum slice worker) d)
    (room : 38 ≤ minimum) (pos : 0 < slice) (i : Nat) (u : Heap.Oracle) :
    let run := machine p (recap a i).budget u d
    After run (Tasks.initial 10 x.initial) (JobSafe run) ↔
      (Accepts a i u → After run (.running x.table) (JobSafe run)) :=
  h.eitherPrefix same room pos i u 0

def AfterPair (p : Schema.Program) (a : HostBox.Request emptyObs) (x : Start)
    (d : Mutex.Machine) (i : Nat) : Prop :=
  ∀ u, Accepts a i u →
    let run := machine p (recap a i).budget u d
    After run (.running x.table) (JobSafe run)

theorem Checked.allPrefix (h : Checked p a x)
    (same : Below (Clock.renew p a minimum slice worker) d)
    (room : 38 ≤ minimum) (pos : 0 < slice) (i : Nat) :
    (∀ u, let run := machine p (recap a i).budget u d
          After run (Tasks.initial 10 x.initial) (JobSafe run)) ↔ AfterPair p a x d i :=
  forall_congr' (fun u => h.prefixIff same room pos i u)

#print axioms Checked.replaced
#print axioms Checked.eitherPrefix
#print axioms Checked.prefixIff
#print axioms Checked.allPrefix
end

/-! Every visible allocation denial returns through the actual
    switch. If all visible allocations succeed, continue exactly
    at the two-cell pool before accepting a socket. -/

section
variable {x : Start}

def Pending (p : Schema.Program) (a : HostBox.Request emptyObs) (x : Start)
    (minimum slice : Nat) (worker : Raw.Budget) (i n : Nat) : Prop :=
  ∀ u, Accepts a i u →
    let run := alternate p a minimum slice worker i u
    Duty run (advance run n x.table x.parent)

theorem Checked.pending (h : Checked p a x) (room : 38 ≤ minimum) (pos : 0 < slice)
    (worker : Raw.Budget) (i n : Nat) :
    (∀ u, let run := alternate p a minimum slice worker i u
          After run (Tasks.initial 10 x.initial) (JobSafe run)) ↔
      Pending p a x minimum slice worker i n :=
  forall_congr' (fun u => h.eitherPrefix (d := Clock.renew p a minimum slice worker)
    (worker := worker) (fun _ _ => rfl) room pos i u n)

#print axioms Checked.pending
end

end Prefix
end Answers
end Startup.Offset
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
