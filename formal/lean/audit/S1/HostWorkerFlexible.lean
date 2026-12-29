import HostWorkerTracker

/-! Separate the proof of the first worker call from the proof
    of its subsequent transitions. A different checked worker entry
    may change the first call but must pay its own clock. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open WorkerTurn (Config Mem)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {q v : Start} {m : Mutex.Machine}
    {r t u : Table} {i tag j n : Nat}

open Constructor.Entry.Dispatch.Rules.Levels.Rounds (Roster Log mutation provision)
variable {a : HostBox.Request emptyObs} {minimum slice k : Nat} {o : Heap.Oracle}
    {xs : Events}

def FirstTurn (b : Raw.Budget) (act : Mutex.Act) :=
  (∃ err, act = .fault err) ∨
    ∃ w, act = .next w ∧ InWorker w ∧ w.ctrl.ticks = 1 ∧ 1 ≤ b.steps

structure ListenerRules (p : Schema.Program) (b : Raw.Budget) (m : Mutex.Machine) : Prop where
  code : layout p = true
  entry : clearEntry p = true
  first : ∀ w, Fresh p w → FirstTurn b (m.dispatch w)
  later : ∀ w, InWorker w → m.dispatch w = Rounds.action p b w
  birth : ∀ w, Issues p w (m.dispatch w)

theorem compatible (code : layout p = true) (entry : clearEntry p = true)
    (agree : WorkerAgreement m p a minimum slice b k o)
    (issued : ∀ w, Issues p w (m.dispatch w)) : ListenerRules p b m := by
  refine ⟨code,entry,?_,?_,issued⟩
  · intro w fresh
    rw [agree w (by rw [(fresh.initial entry).1];decide),
      fresh.dispatch entry a minimum slice b k o]
    cases ok : provision p b w with
    | none => exact .inl ⟨_,rfl⟩
    | some v => exact .inr ⟨v,rfl,provisionedWorker ok⟩
  intro w run
  rw [agree w (by rw [run.actor];decide),run.transparent code a minimum slice b k o]

theorem Meter.advance (h : Meter p b i n r) (law : ListenerRules p b m)
    (live : r.tasks.read i = some (.live tag q))
    (fire : Tasks.Fire m r i tag (m.dispatch q) (.running t)) :
    Meter p b i (n+1) t := by
  rcases h with ⟨rfl,prior,w,read,fresh⟩|⟨_,paid,active⟩
  · cases Option.some.inj (read.symm.trans live)
    have issued := next prior fire
    rcases law.first q fresh with ⟨_,bad⟩|⟨v,step,worker,tick,time⟩
    · rw [bad] at fire
      cases fire
    rw [step] at fire
    cases fire
    right
    refine ⟨Nat.zero_lt_succ _,⟨issued,.inl ⟨v,?_,by omega,fun _ => by omega⟩⟩,?_⟩
    · simp [Tasks.Pool.resume,Tasks.Table.put]
    intro u hit
    simp [Tasks.Pool.resume,Tasks.Table.put] at hit
    subst u
    exact worker
  cases paid.tagged live
  have retained := active q live
  rw [law.later q retained] at fire
  exact .inr ⟨Nat.zero_lt_succ _,paid.own live fire,fun _ hit => stable law.code retained fire hit⟩

theorem ListenerRules.fromRoster (law : ListenerRules p b m) (rows : Roster r)
    (log : Log m r xs t) : Tracked p b r.tasks.next xs t := by
  induction log with
  | start =>
    refine ⟨rows,fun _ _ => rfl,?_⟩
    intro _ low high
    omega
  | @record u z j g w ys before active fire ih =>
    have high := (ih.rows.active active).2.1
    have allowed := law.birth w
    have delta := mutation allowed.2 high fire
    have grow : u.tasks.next ≤ z.tasks.next := by
      rcases delta.next with ⟨same,_⟩|⟨inc,_⟩ <;> omega
    refine ⟨delta.forward ih.rows active,?_,?_⟩
    · intro i bound
      rw [counted,if_neg (show i ≠ j by omega),Nat.add_zero]
      exact ih.future _ (by omega)
    intro i low bound
    rw [counted]
    by_cases old : i < u.tasks.next
    · have paid := ih.issuedAt i low old
      by_cases self : i = j
      · subst i
        rw [if_pos rfl]
        exact paid.advance law active fire
      rw [if_neg self,Nat.add_zero]
      exact paid.other self fire
    rcases delta.next with ⟨same,_⟩|⟨inc,c,f,spawn,_,added⟩
    · omega
    have eq : i = u.tasks.next := by omega
    subst i
    rw [if_neg (by omega),Nat.add_zero,ih.future _ (Nat.le_refl _)]
    have fresh := allowed.1
    rw [spawn] at fresh
    exact .inl ⟨rfl,bound,c,added,fresh⟩

#print axioms compatible
#print axioms Meter.advance
#print axioms ListenerRules.fromRoster

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration
