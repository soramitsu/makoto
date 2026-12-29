import HostCellRelaySchedule

/-! Live shared payloads close the gap between a scheduler action
    and the worker replay check. The worker acquires the captured
    mutex with a valid statistics record and the atomic reads a U64. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Schedule
open Schema Raw.Full Mutex.Accept
open Mutex (Start Table)
open HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b : Raw.Budget} {n : Nat}
    {k : List (Raw.Frame Raw.Window)} {a u : Table} {w : Start}

structure Payloads (a : Table) : Prop where
  mutex : ∃ r s, a.cells.read 1 = some ⟨.mutex,2,EchoLock.stats r s⟩ ∧
    EchoLock.statsValue (EchoLock.stats r s) = true
  counter : ∃ x, a.cells.read 2 = some ⟨.atomic,3,EchoCounter.word x⟩ ∧ Raw.Data.inRange .U64 x = true

theorem Payloads.after (h : Payloads a) (ready : Guarded p f k cells w)
    (live : a.tasks.read 2 = some (.live 14 w))
    (ok : Continuous.Rounds.next p b a = some u) : Payloads u := by
  obtain ⟨_,here,event⟩ := (Continuous.Rounds.turn ok).event
  cases Option.some.inj (here.symm.trans live)
  cases event with
  | record proof =>
    have id := (beforeLock ready proof.checked).2
    change _ = 1 at id
    obtain ⟨_,_,_,_,_,_,_,_,update,current,_⟩ := proof.recorded
    obtain ⟨_,_,_,_,shape⟩ := EchoLock.Record.structural proof.path.recognized
    obtain ⟨r,s,eq,hr,hs,le⟩ := (StatsRefinement.valid_iff shape.stats).mp update.valid
    constructor
    · rw [id,eq] at current
      refine ⟨r,s,current,?_⟩
      change (Raw.Data.inRange .U64 r && Raw.Data.inRange .U64 s && decide (s ≤ r)) = true
      exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hr,hs⟩,decide_eq_true le⟩
    · rw [proof.cells 2 (by rw [id]; decide)]
      exact h.counter
  | @increment _ _ x _ _ _ after cell _ =>
    refine ⟨?_,_,cell,(rangeEq .U64 _).mpr (wrapFits false 64 (x+1))⟩
    rw [after]
    exact h.mutex
  | returned _ done => rw [done]; exact ⟨h.mutex,h.counter⟩

theorem Payloads.along (h : Payloads a) (now : Outcome p f k cells b a)
    (ok : Continuous.Rounds.trace p b n a = some u) : Payloads u := by
  induction n generalizing a with
  | zero => cases ok; exact h
  | succ n ih =>
    rw [Continuous.Rounds.trace] at ok
    obtain ⟨v,go,rest⟩ := Option.bind_eq_some_iff.mp ok
    rcases now with ⟨_,read,ready⟩|⟨done,_⟩
    · exact ih (h.after ready read go) (turn ready read go) rest
    rw [(Continuous.Rounds.finish done).1] at go
    contradiction

theorem Payloads.dispatch (h : Payloads a) (ready : Guarded p f k cells w)
    (live : a.tasks.read 2 = some (.live 14 w)) (b : Raw.Budget) :
    (∃ u, Continuous.Rounds.next p b a = some u) ∨ (mixed p b).dispatch w = .fault .invalid := by
  have dispatch : (mixed p b).dispatch w = Continuous.Rounds.action p b w := by
    rw [mixed]; simp only [ready.held]; rfl
  rw [dispatch]
  cases plan : Continuous.locate p b w with
  | none => exact .inr (by rw [Continuous.Rounds.action,plan])
  | some step =>
    cases step with
    | lock n =>
      cases seen : Continuous.inspect p b n w with
      | none => exact .inr (by simp [Continuous.Rounds.action,plan,Continuous.dispatch,seen])
      | some d =>
        obtain ⟨r,s,old,valid⟩ := h.mutex
        have id : d.request.id = 1 := (beforeLock ready seen).2
        rw [← id] at old
        obtain ⟨u,applied,_⟩ := Continuous.executes live seen old valid
        exact .inl ⟨u,by simp [Continuous.Rounds.next,live,plan,applied]⟩
    | add n =>
      cases seen : Continuous.counter p b n w with
      | none => exact .inr (by simp [Continuous.Rounds.action,plan,seen])
      | some d =>
        obtain ⟨x,old,valid⟩ := h.counter
        have read := Tasks.Selection.readCell_iff.mpr old
        left
        simp [Continuous.Rounds.next,live,plan,seen,read,EchoCounter.word,number,valid,guard]
    | retire =>
      cases seen : Continuous.endAt p b w with
      | none => exact .inr (by simp [Continuous.Rounds.action,plan,seen])
      | some z => exact .inl (by simp [Continuous.Rounds.next,live,plan,seen])

theorem Payloads.refused (h : Payloads a) (ready : Guarded p f k cells w)
    (live : a.tasks.read 2 = some (.live 14 w))
    (blocked : Continuous.Rounds.next p b a = none) (out : Choices.State) :
    Choices.Chosen (mixed p b) a 2 out ↔ out = .fault .invalid := by
  rcases h.dispatch ready live b with ⟨_,ok⟩|fallback
  · rw [blocked] at ok; contradiction
  rw [Continuous.Rounds.selected live fallback]
  constructor
  · intro fire; cases fire; rfl
  · rintro rfl; exact .fault

theorem Payloads.running (h : Payloads a) (ready : Guarded p f k cells w)
    (live : a.tasks.read 2 = some (.live 14 w)) :
    Choices.Chosen (mixed p b) a 2 (.running u) ↔ Continuous.Rounds.next p b a = some u := by
  constructor
  · intro chosen
    cases go : Continuous.Rounds.next p b a with
    | none => cases (h.refused ready live go _).mp chosen
    | some v =>
      cases (worker ready live go _).mp chosen
      rfl
  · intro go; exact (worker ready live go _).mpr rfl

#print axioms Payloads.after
#print axioms Payloads.along
#print axioms Payloads.dispatch
#print axioms Payloads.refused
#print axioms Payloads.running
end Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Schedule
