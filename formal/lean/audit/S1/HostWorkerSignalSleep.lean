import HostWorkerSignalJoint

/-! Only a checked return of the source park installs a new main
    continuation. An unresolved wait retains its cursor and stops main
    selections while allowing any other task to be chosen. -/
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

def sleep (p : Schema.Program) (budget : Raw.Budget) (s : Joint) (now : Nat) :
    Option Joint := do
  let some (.live 10 q) := s.pool.tasks.read 1 | none
  let (state,op) ← Positive.sleep p budget q now s.main
  match op with
  | none => return ⟨s.pool,state⟩
  | some u => return ⟨s.pool.resume 1 10 u,state⟩

def resume (p : Schema.Program) (budget : Raw.Budget) (s : Joint) : Option Joint := do
  let some (.live 10 q) := s.pool.tasks.read 1 | none
  let (state,u) ← Positive.wake p budget q s.main
  return ⟨s.pool.resume 1 10 u,state⟩

inductive Slept (p : Schema.Program) (budget : Raw.Budget) (s : Joint) : Joint → Prop where
  | blocked {q c} (live : s.pool.tasks.read 1 = some (.live 10 q))
      (atPark : Positive.Switched p budget q c)
      (ok : s.main.cancelled = false) (empty : s.main.permit = false) :
      Slept p budget s ⟨s.pool,{s.main with wait := .park none}⟩
  | cancelled {q u} (live : s.pool.tasks.read 1 = some (.live 10 q))
      (stopped : s.main.cancelled = true)
      (ran : Positive.Retried p budget q Positive.codes.cancelled u) :
      Slept p budget s ⟨s.pool.resume 1 10 u,s.main⟩
  | early {q u} (live : s.pool.tasks.read 1 = some (.live 10 q))
      (ok : s.main.cancelled = false) (credit : s.main.permit = true)
      (ran : Positive.Retried p budget q Positive.codes.ok u) :
      Slept p budget s ⟨s.pool.resume 1 10 u,{s.main with permit := false}⟩

theorem slept (ok : sleep p budget s now = some t) : Slept p budget s t := by
  unfold sleep at ok
  split at ok <;> try contradiction
  rename_i q live
  obtain ⟨⟨v,op⟩,ran,out⟩ := Option.bind_eq_some_iff.mp ok
  cases op with
  | none =>
    obtain ⟨c,h,good,none,rfl⟩ := Positive.asleep ran
    cases out
    exact .blocked live h good none
  | some u =>
    cases out
    rcases Positive.immediate ran with ⟨cancel,rfl,retry⟩|⟨good,credit,rfl,retry⟩
    · exact .cancelled live cancel retry
    exact .early live good credit retry

theorem resumed (ok : resume p budget s = some t) :
    ∃ q u x, s.pool.tasks.read 1 = some (.live 10 q) ∧ s.main.wake = some x ∧
      Positive.Retried p budget q x u ∧ t.pool = s.pool.resume 1 10 u ∧
      t.main = {s.main with wake := none} ∧ resume p budget t = none := by
  unfold resume at ok
  split at ok <;> try contradiction
  rename_i q live
  obtain ⟨⟨v,u⟩,hit,out⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨x,got,rfl,retry,_⟩ := Positive.woke hit
  cases out
  refine ⟨q,u,x,live,got,retry,rfl,rfl,?_⟩
  simp [resume,Tasks.Pool.resume,Tasks.Table.put,Positive.wake]

theorem blocked (wait : s.main.wait = .park none) :
    turn p b base s 1 yes = none ∧ resume p budget s = none ∧
    sleep p budget s now = none := by
  cases h : s.pool.tasks.read 1 with
  | none => simp [turn,resume,sleep,h]
  | some slot =>
    cases slot with
    | done => simp [turn,resume,sleep,h]
    | live tag q =>
      by_cases eq : tag = 10
      · subst tag
        have off : Positive.wake p budget q s.main = none := by
          simp [Positive.wake,wait,guard]
        have no : Positive.sleep p budget q now s.main = none := by
          simp [Positive.sleep,wait,guard]
        simp [turn,resume,sleep,h,available,off,no,wait,guard]
      simp [turn,resume,sleep,h,available,wait,guard,eq]


#print axioms slept
#print axioms resumed
#print axioms blocked
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal
