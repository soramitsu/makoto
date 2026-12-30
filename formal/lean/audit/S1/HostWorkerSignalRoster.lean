import HostWorkerSignalEntry

/-! Account for the selected slot in a joint replay. The park and
    its eventual return each count once for task one. A notification
    counts once for its worker, including both source returns. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open WorkerTurn (Config Mem)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {w : Start} {c z : Config} {m : Mem}

open Listener
variable {base : Mutex.Machine} {i tag minimum slice : Nat} {yes : Bool}
    {a : HostBox.Request emptyObs} {act : Mutex.Act} {budget : Raw.Budget}

variable {s t : Joint} {now : Nat}

open Constructor.Entry.Dispatch.Rules.Levels.Rounds (Roster mutation freshPool)
open Duration (Meter ListenerRules Issues countLimit)
variable {xs : List Nat} {r u : Table} {v : Start} {driver : Mutex.Machine}
    {k : Choice} {ks : List Choice}

def slot : Choice → Nat
  | .select i _ | .signal i => i
  | .park _ | .wake => 1

structure Paid (p : Schema.Program) (b : Raw.Budget) (r : Table) (xs : List Nat) : Prop where
  rows : Roster r
  zero : xs.count 0 = 0
  future : ∀ i, r.tasks.next ≤ i → xs.count i = 0
  issued : ∀ i, 2 ≤ i → i < r.tasks.next → Meter p b i (xs.count i) r

theorem initial (p : Schema.Program) (b : Raw.Budget) (v : Start) :
    Paid p b (freshPool v) [] :=
  ⟨(Duration.Single.start v).rows,rfl,fun _ _ => rfl,fun i lo hi => by
    change i < 2 at hi
    omega⟩

theorem charge (h : Paid p b r xs) (live : r.tasks.read i = some (.live tag w))
    (ok : Issues p w act) (ran : Tasks.Fire driver r i tag act (.running u))
    (own : 2 ≤ i → Meter p b i (xs.count i + 1) u)
    (same : i ≠ 1 → u.tasks.next = r.tasks.next) :
    Paid p b u (xs ++ [i]) ∧ u.tasks.next ≤ r.tasks.next + [i].count 1 := by
  obtain ⟨low,high,_⟩ := h.rows.active live
  have step := mutation ok.2 high ran
  have grow : r.tasks.next ≤ u.tasks.next := by
    rcases step.next with ⟨eq,_⟩|⟨inc,_⟩ <;> omega
  refine ⟨⟨step.forward h.rows live,?_,?_,?_⟩,?_⟩
  · simp [h.zero,show i ≠ 0 by omega]
  · intro j above
    simp [h.future j (by omega),show i ≠ j by omega]
  · intro j pos before
    by_cases old : j < r.tasks.next
    · by_cases hit : j = i
      · subst j
        simpa using own pos
      simpa [Ne.symm hit] using (h.issued j pos old).other hit ran
    rcases step.next with ⟨eq,_⟩|⟨inc,child,cont,spawn,_,new⟩
    · omega
    have atNext : j = r.tasks.next := by omega
    subst j
    have fresh := ok.1
    rw [spawn] at fresh
    exact .inl ⟨by simp [h.future _ (Nat.le_refl _),Nat.ne_of_lt high],before,child,new,fresh⟩
  by_cases eq : i = 1
  · simp [eq]
    rcases step.next with ⟨same,_⟩|⟨inc,_⟩ <;> omega
  rw [same eq]
  omega

/-- A listener resume has the same table update as a local
    continuation. The firing rule is used here only for its frame
    property. The actual transition is provided by the joint trace. -/
theorem primary (base : Mutex.Machine) (h : Paid p b r xs) (live : r.tasks.read 1 = some (.live 10 w)) (v : Start) :
    Paid p b (r.resume 1 10 v) (xs ++ [1]) :=
  (charge (driver := base)
    (act := .next v) h live ⟨trivial,trivial⟩ .next (by intro;omega) (by intro; rfl)).1

theorem idle (h : Paid p b r xs) : Paid p b r (xs ++ [1]) := by
  refine ⟨h.rows,by simp [h.zero],?_,?_⟩
  · intro i limit
    have := h.rows.cursor
    simp [h.future i limit,show 1 ≠ i by omega]
  intro i lo hi
  simpa [show 1 ≠ i by omega] using h.issued i lo hi


#print axioms initial
#print axioms charge
#print axioms primary
#print axioms idle
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal
