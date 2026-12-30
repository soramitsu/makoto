import HostMixedRefusedVisible

/-! Evaluate any alternative oracle through the two checked
    installations. Only a visible differing grant can remove the
    parent before reaching the socket service. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC
set_option autoImplicit false
set_option maxHeartbeats 550000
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

section
variable {kind : Tasks.Kind} {dest : Mutex.Start} {minimum slice : Nat}
    {c : Tasks.Cell Raw.Full.Value}

def alternate (p : Schema.Program) (a : HostBox.Request emptyObs)
    (minimum slice : Nat) (worker : Raw.Budget) (i : Nat) (u : Heap.Oracle) :=
  machine p (recap a i).budget u (Clock.renew p a minimum slice worker)

theorem oneStep (h : Clock.Ready bs p a s) (room : 38 ≤ minimum)
    (pos : 0 < slice) (worker : Raw.Budget) (i : Nat) (u : Heap.Oracle) :
    let run := alternate p a minimum slice worker i u
    advance run 1 s.table s.parent =
      if 57 ≤ max minimum (38+slice) then .running (Guard.launch s) else .fault .limit := by
  let m := Clock.renew p a minimum slice worker
  let run := alternate p a minimum slice worker i u
  have same : run.dispatch s.parent = m.dispatch s.parent :=
    covered (Clock.activeEntry pos i minimum p a worker) (skippedNode h.clear.1)
  let j := Clock.allowedUntil minimum slice s.parent
  have eq : j = max minimum (38+slice) := by simp only [j,Clock.allowedUntil,h.ticks.2.2]
  have permit := h.admission (n := j) (Nat.le_trans room (Clock.included _ _ _).1)
  change advance run 1 s.table s.parent = _
  rw [advance,same,← eq]
  by_cases paid : 57 ≤ j
  · rw [if_pos paid]
    have go : m.dispatch s.parent = .next s.launch :=
      (permit.accepted (by rw [h.cost];exact paid) worker).1
    rw [go]
    rfl
  rw [if_neg paid]
  have stop : m.dispatch s.parent = .fault .limit :=
    (permit.refused (by rw [h.cost];exact Nat.lt_of_not_le paid) worker).1
  rw [stop]

def Compatible (a : HostBox.Request emptyObs) (s : Clock.Setup) (i : Nat) (u : Heap.Oracle) : Prop :=
  (i ≤ 29 ∨ u s.initial.data.next = a.oracle s.initial.data.next) ∧
  (i ≤ 34 ∨ u s.middle.data.next = a.oracle s.middle.data.next)

theorem entryTest (h : Clock.Ready bs p a s) (room : 38 ≤ minimum)
    (pos : 0 < slice) (worker : Raw.Budget) (i : Nat) (u : Heap.Oracle) :
    let run := alternate p a minimum slice worker i u
    After run (Tasks.initial 10 s.initial) (JobSafe run) ↔
      (Compatible a s i u → 57 ≤ max minimum (38+slice) ∧
        After run (.running (Guard.launch s)) (JobSafe run)) := by
  let run := alternate p a minimum slice worker i u
  let t := Clock.installed (Clock.pool s.initial) ⟨.mutex,2,s.mu⟩ s.middle
  have fixed : Prefix.Below (Clock.renew p a minimum slice worker) (Clock.renew p a minimum slice worker) :=
    fun _ _ => rfl
  have one := fixed.compared (r := Clock.pool s.initial) (a := a) (kind := .mutex)
    h.first (firstStage h) room (by rw [h.ticks.1];omega) pos u i 4
  have two := fixed.compared (r := t) (a := a) (kind := .atomic)
    h.second (secondStage h) room (by rw [h.ticks.2.1];omega) pos u i 1
  dsimp only at one two ⊢
  rw [h.ticks.1] at one
  rw [h.ticks.2.1] at two
  change advance run 4 t s.middle = if i ≤ 34 ∨ u s.middle.data.next = a.oracle s.middle.data.next
      then advance run 1 s.table s.parent else .exit (number 2 .U8) at two
  change advance run 7 (Clock.pool s.initial) s.initial =
    if i ≤ 29 ∨ u s.initial.data.next = a.oracle s.initial.data.next
      then advance run 4 t s.middle else .exit (number 2 .U8) at one
  rw [residual _ _ 7,one,two,oneStep h room pos worker i u]
  unfold Compatible
  split <;> rename_i first
  · split <;> rename_i second
    · split <;> rename_i fit <;> simp [Duty,first,second,fit]
    simp [Duty,second]
  simp [Duty,first]

#print axioms oneStep
#print axioms entryTest
end

/-! Only visible grants constrain the alternative oracle. Keep
    every later allocation observable by the real machine. The
    selected tape supplies a compatible witness at every deadline. -/

section
variable {kind : Tasks.Kind} {dest : Mutex.Start} {minimum slice : Nat}
    {c : Tasks.Cell Raw.Full.Value}

theorem allocation (ok : Clock.install p a q i kind = some (c,dest))
    (stage : Staged q kind) : a.oracle q.data.next = true := by
  simp only [Clock.install,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Bool.and_eq_true] at ok
  obtain ⟨req,made,w,wrap,_,⟨⟨_,sel⟩,_⟩,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i result pass
  exact answered stage made wrap sel pass

def Accepts (a : HostBox.Request emptyObs) (i : Nat) (u : Heap.Oracle) : Prop :=
  (i ≤ 29 ∨ u a.next = true) ∧ (i ≤ 34 ∨ u (a.next+1) = true)

theorem accepted (h : Clock.Ready bs p a s) (i : Nat) (u : Heap.Oracle) :
    Compatible a s i u ↔ Accepts a i u := by
  have first : a.oracle s.initial.data.next = true := allocation (a := recap a 38) h.first (firstStage h)
  have second : a.oracle s.middle.data.next = true := allocation (a := recap a 38) h.second (secondStage h)
  unfold Compatible Accepts
  rw [first,second,consumed h.first,initial h]

def Suffixes (p : Schema.Program) (a : HostBox.Request emptyObs) (s : Clock.Setup)
    (minimum slice : Nat) (worker : Raw.Budget) (i : Nat) : Prop :=
  ∀ u, Accepts a i u →
    let run := alternate p a minimum slice worker i u
    After run (.running (Guard.launch s)) (JobSafe run)

theorem alternativesAt (h : Clock.Ready bs p a s) (room : 38 ≤ minimum)
    (pos : 0 < slice) (worker : Raw.Budget) (i : Nat) :
    (∀ u, let run := alternate p a minimum slice worker i u
          After run (Tasks.initial 10 s.initial) (JobSafe run)) ↔
      57 ≤ max minimum (38+slice) ∧ Suffixes p a s minimum slice worker i := by
  constructor
  · intro all
    have each := fun u => (entryTest h room pos worker i u).mp (all u)
    exact ⟨(each a.oracle ⟨.inr rfl,.inr rfl⟩).1,
      fun u grant => (each u ((accepted h i u).mpr grant)).2⟩
  rintro ⟨paid,after⟩ u
  exact (entryTest h room pos worker i u).mpr
    (fun both => ⟨paid,after u ((accepted h i u).mp both)⟩)

#print axioms allocation
#print axioms accepted
#print axioms alternativesAt
end

end Answers
end Startup.Offset
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
