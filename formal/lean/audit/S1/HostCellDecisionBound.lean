import HostCellDecisionComplete

/-! Bound every schedule, including prefixes that have not stopped.
    Count a possible parent reply conversion and a possible worker
    return separately. The final parent cutoff costs one more turn. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Decision
open Schema Raw.Full HostReserve.VC.Package.Echo.Parent
open Choices
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

variable {m : Mutex.Machine} {a u : Table} {k i n : Nat} {path : Nat → Choices.State}
    {ids : Nat → Nat}

def conversion (m : Mutex.Machine) : Option (Tasks.Thread Start Raw.Full.Value) → Nat
  | some (.live _ q) => match m.dispatch q with | .next _ => 1 | _ => 0
  | _ => 0

def returning : Option (Tasks.Thread Start Raw.Full.Value) → Nat
  | some (.live _ _) => 1
  | _ => 0

def remainingTurns (m : Mutex.Machine) (a : Table) :=
  conversion m (a.tasks.read 1) + returning (a.tasks.read 2)

theorem Ending.decreases (ready : Ending m a) (move : Tasks.Step m (.running a) (.running u)) :
    remainingTurns m u < remainingTurns m a := by
  obtain ⟨⟨q,parent,wait⟩,right,rest⟩ := ready
  cases move with
  | @schedule _ j tag v _ read fire =>
    by_cases first : j = 1
    · subst j
      rw [parent] at read
      cases read
      rcases wait with stop | ⟨next,advance,limit⟩
      · rw [stop] at fire
        cases fire
      · rw [advance] at fire
        cases fire
        simp [remainingTurns,Tasks.Pool.resume,Tasks.Table.put,parent,conversion,advance,limit]
    by_cases second : j = 2
    · subst j
      rcases right with done | ⟨t,found,finish⟩
      · rw [done] at read
        cases read
      rw [found] at read
      cases read
      rw [finish] at fire
      cases fire
      simp [remainingTurns,Tasks.Table.put,found,returning]
    rw [rest j first second] at read
    contradiction

theorem Run.continues (run : Run m path ids n) (pool : path i = .running a) (long : i+1 < n) :
    ∃ u, path (i+1) = .running u ∧ Chosen m a (ids i) (.running u) := by
  obtain ⟨u,eq,_⟩ := run (i+1) long
  exact ⟨u,eq,eq ▸ (run i (by omega)).task pool⟩

theorem Ending.bound (ready : Ending m a) (run : Run m path ids n) (pool : path i = .running a)
    (cap : remainingTurns m a ≤ k) : n ≤ i + k + 1 := by
  induction k using Nat.strongRecOn generalizing a i with
  | ind k ih =>
    by_cases long : i+1 < n
    · obtain ⟨u,eq,_⟩ := run.continues pool long
      have move := (run i (by omega)).move
      rw [pool,eq] at move
      have drop := ready.decreases move
      have tail : Ending m u := ready.move move
      have short := ih (remainingTurns m u) (by omega) tail eq (Nat.le_refl _)
      omega
    · omega

variable {p : Schema.Program} {o : Heap.Oracle} {s : Chain} {z w child launch : Start}
    {b : Goal.EchoStart.Body} {g : Func} {accept deny : Post.Config}

/-- If both tasks have advanced since the fork, the parent already
    sits at the limit. Its option conversion cannot be billed again. -/
theorem Response.remaining [Goal.Meaning] (res : Response p b w a u)
    (checked : Checked p s launch z child g deny accept)
    (one : o 0 = true) (two : o 1 = true)
    (stage : Stage (incoming s o launch) z child w deny accept a k)
    (live : a.tasks.read 2 = some (.live 14 w)) :
    remainingTurns (host p o) u ≤ k+1 := by
  have worker : returning (u.tasks.read 2) ≤ 1 := by
    unfold returning
    split <;> decide
  have parent : conversion (host p o) (u.tasks.read 1) ≤ k := by
    rw [res.parent]
    by_cases pos : 0 < k
    · unfold conversion
      split
      · split <;> omega
      · omega
    · obtain ⟨header,input⟩ := checked.inspect
      obtain ⟨_,_,launchFn⟩ := checked.launchFn
      obtain ⟨_,yes⟩ := checked.granted
      have h := Accept.scheduled input launchFn one two
      have done : (host p o).dispatch (Choices.held z true accept) = .fault .limit :=
        cutoff (z := z) (Post.fromSpawn h true yes).1.path
      cases stage with
      | closed =>
        change none = some (.live 14 w : Tasks.Thread Start Raw.Full.Value) at live
        contradiction
      | together =>
        change conversion (host p o) (some (.live 10 (Choices.held z true accept))) ≤ 0
        simp [conversion,done]
      | _ => omega
  exact Nat.add_le_add parent worker

theorem afterFork [Goal.Meaning] (checked : Checked p s launch z child g deny accept)
    (one : o 0 = true) (two : o 1 = true) (no : (WorkerTurn.first z).status ≤ 0)
    {decl : Func} {sp : Span} (worker : Goal.EchoStart.Worker p decl b sp)
    (d : Child.Dispatch p decl b z root.budget cells 1 0 child w)
    (rows : Exhaustive (host p o) (incoming s o launch) z child w deny accept (WorkerTurn.handle p))
    (stage : Stage (incoming s o launch) z child w deny accept a k)
    (run : Run (host p o) path ids n) (pool : path i = .running a) : n ≤ i+k+3 := by
  induction k using Nat.strongRecOn generalizing a i with
  | ind k ih =>
    by_cases long : i+1 < n
    · obtain ⟨u,eq,event⟩ := run.continues pool long
      rcases continuing rows stage event with ⟨r,next,lt⟩|⟨_,live,fire⟩
      · have short := ih r lt next eq
        omega
      · obtain ⟨_,_,_,close⟩ := checked.close
        have fresh : a.cells.read 2 = some ⟨.atomic,3,EchoCounter.word 0⟩ := by
          rw [(Choices.reachable rows stage).2]
          exact WorkerTurn.resident s o
        obtain ⟨same,v,res,actual⟩ := firstAction worker d checked.handoff close checked.accepted fresh o
        subst decl
        cases (actual _).mp fire
        have reply : (WorkerTurn.first w).status ≤ 0 := by
          unfold WorkerTurn.first
          rw [d.stable.2.2.1]
          exact no
        have ready := res.ending checked one two d worker stage live reply
        have cap := res.remaining checked one two stage live
        have short := ready.bound run eq cap
        omega
    · omega

/-- Every prefix is bounded. The two wrapper denials have their own
    exact upper bounds. The granted path has at most thirteen turns
    including the terminal action. -/
theorem bounded [Goal.Meaning] (checked : Checked p s launch z child g deny accept)
    (no : (WorkerTurn.first z).status ≤ 0) (beg : path 0 = .running s.firstPool)
    (run : Run (host p o) path ids n) :
    n ≤ if o 0 && o 1 then 13 else if o 0 then 6 else 3 := by
  obtain ⟨header,input⟩ := checked.inspect
  have before := prelude input o (WorkerTurn.handle p)
  split
  · rename_i ok
    rw [if_pos ok] at before
    by_cases long : 7 ≤ n
    · have fork := before.agrees path beg (fun j lt => (run j (by omega)).move)
      obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨_,_,launchFn⟩ := checked.launchFn
      obtain ⟨_,refused⟩ := checked.refused
      obtain ⟨_,granted⟩ := checked.granted
      obtain ⟨_,_,_,_,_,worker,d,rows⟩ :=
        exhaustive input launchFn one two refused granted (WorkerTurn.handle p)
      exact afterFork checked one two no worker d rows .fork run fork
    · omega
  · rename_i bad
    rw [if_neg bad] at before
    apply Nat.le_of_not_lt
    intro long
    have final := before.agrees path beg (fun j lt => (run j (by omega)).move)
    have step := (run _ long).move
    rw [final] at step
    cases step

/-- The numerical bound also applies directly to the unlabeled Step
    relation, without a supplied trace of scheduler identifiers. -/
theorem boundedSteps [Goal.Meaning] (checked : Checked p s launch z child g deny accept)
    (no : (WorkerTurn.first z).status ≤ 0) (beg : path 0 = .running s.firstPool)
    (moves : ∀ j, j < n → Tasks.Step (host p o) (path j) (path (j+1))) : n ≤ 13 := by
  have chooseId (j : Nat) : ∃ id, j < n → At (host p o) (path j) id (path (j+1)) := by
    by_cases lt : j < n
    · have chosen {x y : Choices.State} (step : Tasks.Step (host p o) x y) :
          ∃ id, At (host p o) x id y := by
        cases step with
        | schedule active fired => exact ⟨_,_,rfl,_,_,active,fired⟩
      obtain ⟨id,event⟩ := chosen (moves j lt)
      exact ⟨id,fun _ => event⟩
    · exact ⟨1,fun hi => (lt hi).elim⟩
  have run : Run (host p o) path (fun j => Classical.choose (chooseId j)) n :=
    fun j => Classical.choose_spec (chooseId j)
  have bound := bounded checked no beg run
  split at bound
  · exact bound
  · split at bound <;> omega

theorem finite [Goal.Meaning] (checked : Checked p s launch z child g deny accept)
    (no : (WorkerTurn.first z).status ≤ 0) (beg : path 0 = .running s.firstPool) :
    ¬ ∀ j, Tasks.Step (host p o) (path j) (path (j+1)) := by
  intro steps
  have bad := boundedSteps (n := 14) checked no beg (fun j _ => steps j)
  omega

private theorem extendTrace {out : Choices.State}
    (beg : path 0 = .running s.firstPool)
    (moves : ∀ j, j < n → Tasks.Step m (path j) (path (j+1)))
    (next : Tasks.Step m (path n) out) :
    ∃ trace : Nat → Choices.State, trace 0 = .running s.firstPool ∧ trace (n+1) = out ∧
      ∀ j, j < n+1 → Tasks.Step m (trace j) (trace (j+1)) := by
  refine ⟨fun j => if j ≤ n then path j else out,by simp [beg],
    by simp [show ¬ n+1 ≤ n by omega],?_⟩
  intro j hi
  by_cases lt : j < n
  · simpa only [if_pos (show j ≤ n by omega),if_pos (show j+1 ≤ n by omega)] using moves j lt
  · have eq : j = n := by omega
    subst j
    simpa [show ¬ n+1 ≤ n by omega] using next

/-- Every reached state can complete to the unique terminal. This also
    excludes a vacuous terminal classification caused by divergence. -/
theorem completes [Goal.Meaning] {x : Choices.State}
    (checked : Checked p s launch z child g deny accept)
    (no : (WorkerTurn.first z).status ≤ 0)
    (reach : Tasks.Reachable (host p o) (.running s.firstPool) x) :
    Tasks.Reachable (host p o) x (if o 0 && o 1 then .fault .limit else .exit (number 2 .U8)) := by
  have finish (room : Nat) {t : Choices.State} (here : Tasks.Reachable (host p o) (.running s.firstPool) t)
      {trace : Nat → Choices.State} {len : Nat} (beg : trace 0 = .running s.firstPool)
      (moves : ∀ j, j < len → Tasks.Step (host p o) (trace j) (trace (j+1)))
      (last : trace len = t) (left : 13 ≤ len + room) :
      Tasks.Reachable (host p o) t (if o 0 && o 1 then .fault .limit else .exit (number 2 .U8)) := by
    induction room using Nat.strongRecOn generalizing t trace len with
    | ind room ih =>
      by_cases more : ∃ y, Tasks.Step (host p o) t y
      · obtain ⟨y,next⟩ := more
        obtain ⟨longer,first,final,run⟩ := extendTrace beg moves (last.symm ▸ next : Tasks.Step _ (trace len) y)
        have limit := boundedSteps checked no first run
        have tail := ih (room-1) (by omega) (.step here next) first run final (by omega)
        have join {u v : Choices.State} (a : Tasks.Step (host p o) t u)
            (b : Tasks.Reachable (host p o) u v) : Tasks.Reachable (host p o) t v := by
          induction b with
          | refl => exact .step .refl a
          | step _ mov previous => exact .step previous mov
        exact join next tail
      · have stopped : Stopped (host p o) t := fun u mov => more ⟨u,mov⟩
        rw [← terminals checked no here stopped]
        exact .refl
  obtain ⟨_,_,_,beg,run,last⟩ := scheduled reach
  exact finish 13 reach beg (fun j hi => (run j hi).move) last (by omega)

#print axioms boundedSteps
#print axioms finite
#print axioms completes
#print axioms Ending.decreases
#print axioms Ending.bound
#print axioms Response.remaining
#print axioms afterFork
#print axioms bounded
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Decision
