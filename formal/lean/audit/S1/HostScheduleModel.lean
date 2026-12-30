import HostRegistryExact

/-! Project cooperative control to one fixed Tasks machine. A host
    action supplies the tick counter, dynamic branch information and
    the return payload. The machine chooses its own next instruction
    from the actual Core. No answer supplies a PC or a spawn target.
    This projection intentionally forgets cell contents and waits. -/
namespace Makoto.S1.Cooperative.Network.Registry.Simulation
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

variable {C V : Type} {cur : Raw.Cursor C} {p : Program} {b : Raw.Budget}
    {x : System C V} {a : Answer V} {c : Codes V} {y : Raw.Config C}

structure Signal (V : Type) where
  ticks : Nat
  condition : Bool
  arm : Nat
  valid : Bool
  failed : Bool
  others : Bool
  folded : Bool
  value : V
  deriving DecidableEq

def request (s : Pool V) (a : Answer V) : Signal V :=
  ⟨s.spent,a.localStep.condition,a.localStep.arm,a.localStep.valid,
    a.localStep.failed,!(liveOthers s).isEmpty,a.localStep.folded,a.value⟩

def advice (r : Signal V) (op : Op) : Raw.Advice :=
  ⟨r.condition,r.arm,r.valid,r.failed,r.others,switches op,r.folded⟩

theorem sameAdvice (s : Pool V) (a : Answer V) (op : Op) :
    advice (request s a) op = advise s a op := rfl

structure Job (C V : Type) where
  state : Raw.Config C
  reply : Option (Signal V)

abbrev Response (V : Type) := Sum (Signal V) V
abbrev Table (C V : Type) := Tasks.Pool (Job C V) (Response V)
abbrev Model (C V : Type) := Tasks.Machine (Job C V) (Response V) Raw.Trap
abbrev Action (C V : Type) := Tasks.Action (Job C V) (Response V) Raw.Trap

def enact (cur : Raw.Cursor C) (p : Program) (op : Op) (v : V) (e : Raw.Event C) :
    Action C V :=
  match e.status with
  | .abort why => .fault why
  | .returned => .ret (.inr v)
  | _ =>
    match op with
    | .spawn fid =>
      match Raw.beginAt cur p fid with
      | none => .fault .unknownCallee
      | some child => .spawn 0 ⟨child,none⟩ (fun _ => ⟨e.state,none⟩)
    | _ => .next ⟨e.state,none⟩

def dispatch (cur : Raw.Cursor C) (p : Program) (b : Raw.Budget) (job : Job C V) : Action C V :=
  match job.reply with
  | none =>
    .host (fun msg => msg.isLeft) (fun msg => {job with reply := msg.getLeft?})
  | some reply =>
    let op := command cur p job.state
    let cfg := {job.state with ticks := reply.ticks}
    enact cur p op reply.value (Raw.step cur p b (advice reply op) cfg)

def model (cur : Raw.Cursor C) (p : Program) (b : Raw.Budget) : Model C V :=
  ⟨dispatch cur p b,fun _ v _ => v⟩

def event (cur : Raw.Cursor C) (p : Program) (b : Raw.Budget)
    (s : Pool V) (a : Answer V) (y : Raw.Config C) :=
  Raw.step cur p b (advise s a (command cur p y)) {y with ticks := s.spent}

theorem decoded (s : Pool V) (a : Answer V) (y : Raw.Config C) :
    (model cur p b).dispatch ⟨y,some (request s a)⟩ =
      enact cur p (command cur p y) a.value (event cur p b s a y) := rfl

def view : Option (Tasks.Thread (Job C V) (Response V)) → Option (Nat × Job C V)
  | some (.live tag q) => some (tag,q)
  | _ => none

def running (y : Raw.Config C) : Nat × Job C V := (0,⟨y,none⟩)

def Matches (x : System C V) (t : Table C V) :=
  t.tasks.next = x.pool.next ∧ ∀ i, view (t.tasks.read i) = (x.stack i).map running

def first (y : Raw.Config C) : Table C V :=
  ⟨Tasks.Table.empty.push (.live 0 ⟨y,none⟩),Tasks.Table.empty⟩

theorem initialTable {fid : Nat} (seed : Seed) (start : Raw.beginAt cur p fid = some y) :
    Matches (initial cur p fid seed : System C V) (first y) := by
  refine ⟨rfl,?_⟩
  intro i
  by_cases main : i = 1 <;>
    simp [first,Tasks.Table.push,Tasks.Table.put,Tasks.Table.empty,initial,view,main,start,running]

variable {t : Table C V}

theorem visible (same : Matches x t) (seen : x.stack x.pool.current.id = some y) :
    t.tasks.read x.pool.current.id = some (.live 0 ⟨y,none⟩) := by
  have eq := same.2 x.pool.current.id
  rw [seen] at eq
  unfold view at eq
  split at eq
  · simp [running] at eq
    grind
  · contradiction

#print axioms sameAdvice
#print axioms decoded
#print axioms initialTable
#print axioms visible
end Makoto.S1.Cooperative.Network.Registry.Simulation
