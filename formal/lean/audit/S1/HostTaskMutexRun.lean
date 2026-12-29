import HostTaskMutexOwners

/-! Executable scheduler selections for the mutex driver. A callback
    uses the chosen oracle and reads the payload from the current pool.
    A blocked join, missing task or wrong cell gives no step. -/
namespace Makoto.S1.HostReserve.VC.Scheduled.Mutex
open HostBox
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

abbrev Pool (A : Type) (obs : Obs) := Tasks.Pool (Frame (Pc A)) (Payload A obs)
abbrev State (A : Type) (obs : Obs) := Tasks.State (Frame (Pc A)) (Payload A obs) Raw.Full.Fault

structure Decision where
  id : Nat
  spawn : Bool
  oracle : Tasks.Oracle

variable {A : Type} {obs : Obs} {p : Schema.Program} {x : A} {left right : List (Callback A)}
  {d : Decision} {pc k : Pc A} {op : Callback A} {j tag : Nat} {r : Pool A obs}
  {out : State A obs}

def job : Pc A → Option (Nat × Callback A × Pc A)
  | .parent j h (op::more) => some (j,op,.parent j h more)
  | .child j (op::more) => some (j,op,.child j more)
  | _ => none

theorem issue (ok : job pc = some (j,op,k)) :
    (driver x left right obs).issue pc = .schedule (.withLock j 2 (lock op k)) := by
  unfold job at ok
  split at ok <;> cases ok <;> rfl

def simple (r : Pool A obs) (d : Decision) (tag : Nat) :
    Tasks.Action (Frame (Pc A)) (Payload A obs) Raw.Full.Fault → Option (State A obs)
  | .newCell c k =>
    some (.running {r.resume d.id tag (k r.cells.next) with cells := r.cells.push c})
  | .spawn t child k => some (.running (Tasks.Selection.fork r d.id tag t child k d.spawn))
  | .join j t k => (Tasks.Selection.resultAt r j t).map fun v =>
    .running {r with tasks := (r.resume d.id tag (k v)).tasks.put j none}
  | .ret v => if d.id = Tasks.mainId then some (.exit v)
    else some (.running {r with tasks := r.tasks.put d.id (some (.done tag v))})
  | .fault why => some (.fault why)
  | _ => none

def tick (p : Schema.Program) (x : A) (left right : List (Callback A))
    (r : Pool A obs) (d : Decision) : Option (State A obs) :=
  match r.tasks.read d.id with
  | some (.live tag (.task pc)) =>
    match job pc with
    | none => simple r d tag (dispatch p (driver x left right obs) (.task pc))
    | some (j,op,k) =>
      match Tasks.Selection.readCell r j .mutex 2 with
      | some (.value old) => some (committed r d.id tag j k (op old d.oracle))
      | _ => none
  | _ => none

variable [DecidableEq (Payload A obs)]

theorem simpleFire {a : Tasks.Action (Frame (Pc A)) (Payload A obs) Raw.Full.Fault}
    {m : Tasks.Machine (Frame (Pc A)) (Payload A obs) Raw.Full.Fault}
    (ok : simple r d tag a = some out) : Tasks.Fire m r d.id tag a out := by
  cases a <;> rw [simple] at ok <;> try contradiction
  case newCell => cases ok; exact .newCell
  case fault => cases ok; exact .fault
  case ret =>
    split at ok <;> cases ok
    · exact .exit (by assumption)
    · exact .finish (by assumption)
  case spawn =>
    cases ok
    rw [Tasks.Selection.fork]
    split
    · exact .spawnYes
    · exact .spawnNo
  case join =>
    obtain ⟨v,done,eq⟩ := Option.map_eq_some_iff.mp ok
    cases eq
    exact .join (Tasks.Selection.resultAt_iff.mp done)

theorem steps (ok : tick p x left right r d = some out) :
    Tasks.Step (machine p (driver x left right obs)) (.running r) out := by
  unfold tick at ok
  split at ok <;> try contradiction
  rename_i tag pc ready
  apply Tasks.Step.schedule ready
  split at ok
  · exact simpleFire ok
  · rename_i j op k action
    split at ok <;> try contradiction
    rename_i v read
    cases ok
    exact (fire (issue action) (Tasks.Selection.readCell_iff.mp read)).mpr ⟨d.oracle,rfl⟩

/-- An explicit schedule includes only accepted decisions. -/
def execute (p : Schema.Program) (x : A) (left right : List (Callback A)) :
    State A obs → List Decision → Option (State A obs)
  | out,[] => some out
  | .running r,d::ds => (tick p x left right r d).bind fun next => execute p x left right next ds
  | _,_::_ => none

theorem reachable {before : State A obs} {ds : List Decision}
    (ok : execute p x left right before ds = some out) :
    Tasks.Reachable (machine p (driver x left right obs)) before out := by
  suffices ∀ start, Tasks.Reachable (machine p (driver x left right obs)) start before →
      Tasks.Reachable (machine p (driver x left right obs)) start out from this _ .refl
  induction ds generalizing before with
  | nil =>
    rw [execute] at ok
    cases ok
    exact fun _ prev => prev
  | cons d ds ih =>
    intro start prev
    cases before <;> rw [execute] at ok <;> try contradiction
    obtain ⟨state,hit,later⟩ := Option.bind_eq_some_iff.mp ok
    exact ih later start (.step prev (steps hit))

#print axioms issue
#print axioms simpleFire
#print axioms steps
#print axioms reachable
end Makoto.S1.HostReserve.VC.Scheduled.Mutex
