import HostScheduleResultSlots

/-! Replay cooperative operations with explicit reclamation steps. -/
namespace Makoto.S1.Cooperative.Network.Registry.Simulation.Results.Reaping
open Schema
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {C V : Type} {cur : Raw.Cursor C} {p : Schema.Program} {b : Raw.Budget}
    {s : Pool V} {R : Nat → V → Prop} {P : Nat → Prop}
    {x : System C V} {a : Answer V} {c : Codes V} {y : Raw.Config C}
    {t u : Table C V} {op : Op} {e : Raw.Event C}

/- A normal signal stores its original tick count plus one. Tick zero
    with a target in the arm field requests a join. No signal supplies
    the instruction pointer, spawn target or resumed stack. -/
def execute (r : Signal V) : Signal V := {r with ticks := r.ticks+1}

def collect (i : Nat) (v : V) : Signal V := ⟨0,false,i,false,false,false,false,v⟩

def dispatchOne (cur : Raw.Cursor C) (p : Schema.Program) (b : Raw.Budget) (job : Job C V) :
    Action C V :=
  match job.reply with
  | none => dispatch cur p b job
  | some r =>
    match r.ticks with
    | 0 => .join r.arm 0 (fun _ => ⟨job.state,none⟩)
    | n+1 => dispatch cur p b ⟨job.state,some {r with ticks := n}⟩

def machine (cur : Raw.Cursor C) (p : Schema.Program) (b : Raw.Budget) : Model C V :=
  ⟨dispatchOne cur p b,fun _ v _ => v⟩

theorem actual (s : Pool V) (a : Answer V) (y : Raw.Config C) :
    (machine cur p b).dispatch ⟨y,some (execute (request s a))⟩ =
      enact cur p (command cur p y) a.value (event cur p b s a y) := rfl

theorem requestJoin (i : Nat) (v : V) (y : Raw.Config C) :
    (machine cur p b).dispatch ⟨y,some (collect i v)⟩ =
      .join i 0 (fun _ => ⟨y,none⟩) := rfl

variable [DecidableEq V] {i : Nat}

theorem signal (active : t.tasks.read i = some (.live 0 ⟨y,none⟩)) (r : Signal V) :
    Tasks.Step (machine cur p b) (.running t) (.running (told t i y r)) := by
  apply Tasks.Step.schedule active
  exact Tasks.Fire.host (x := Sum.inl r) rfl

def erase (t : Table C V) (j : Nat) : Table C V := {t with tasks := t.tasks.put j none}

omit [DecidableEq V] in
theorem resumeSame (active : t.tasks.read i = some (.live 0 ⟨y,none⟩)) (r : Signal V) :
    moved (told t i y r) i y = t := by
  have same : ((moved (told t i y r) i y).tasks.read) = t.tasks.read := by
    funext k
    by_cases eq : k = i <;> simp [moved,told,Tasks.Pool.resume,Tasks.Table.put,eq,active]
  exact congrArg (fun read => Tasks.Pool.mk ⟨t.tasks.next,read⟩ t.cells) same

theorem removeDone {j : Nat} {v : V}
    (active : t.tasks.read i = some (.live 0 ⟨y,none⟩)) (done : Recorded t j v) :
    Steps (machine cur p b) 2 t (erase t j) := by
  have ne : j ≠ i := by
    rintro rfl
    unfold Recorded at done
    rw [active] at done
    cases done
  let r := collect j v
  have kept : (told t i y r).tasks.read j = some (.done 0 (.inr v)) := by
    simpa only [told,Tasks.Pool.resume,Tasks.Table.put,if_neg ne] using done
  refine .step (signal active r) (.step (Tasks.Step.schedule (engaged _ _ _) ?_) (.done _))
  have move : Tasks.Fire (machine cur p b) (told t i y r) i 0
      (.join j 0 (fun _ => ⟨y,none⟩)) (.running (erase (moved (told t i y r) i y) j)) :=
    .join kept
  rw [resumeSame active] at move
  exact move

#print axioms actual
#print axioms requestJoin
#print axioms signal
#print axioms resumeSame
#print axioms removeDone
end Makoto.S1.Cooperative.Network.Registry.Simulation.Results.Reaping
