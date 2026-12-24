import CooperativeSchedule
import CooperativeCells
import RawSimulation

/-! Cooperative scheduler for full Core control. The raw instruction and
    resolved callee select the task effect. The data interpreter supplies
    dynamic operands, call success, return values and allocation decisions.
    Ordinary local evaluation and external services stay at that interface. -/
namespace Makoto.S1.Cooperative.Network
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

inductive Op where
  | ordinary
  | spawn (fid : Nat)
  | enterLock
  | sync (op : SyncOp)
  | sleep (relative : Bool)
  | steady

def decode (p : Program) (stmt : Stmt) : Op :=
  match stmt.kind with
  | .Spawn _ fid _ => .spawn fid
  | .WithLock .. => .enterLock
  | .Call _ (.Fn fid) _ _ =>
    match p.fns[fid]? with
    | some f =>
      match f.body,f.intrinsic with
      | none,some (.Sync op) => .sync op
      | none,some (.Host .Sleep) => .sleep true
      | none,some (.Host .SleepUntil) => .sleep false
      | none,some (.Host .SteadyMs) => .steady
      | _,_ => .ordinary
    | _ => .ordinary
  | _ => .ordinary

def switches : Op → Bool
  | .sync .TaskJoin | .sync .TaskYield | .sync .TaskPark | .sleep _ => true
  | _ => false

inductive Terminal (V : Type) where
  | live
  | returned (v : V)
  | fault (reason : Raw.Trap)
  | deadlock
  | invalid

inductive Reply (V : Type) where
  | data (x : V)
  | handle (task : Option Nat)
  | id (i : Nat)
  | locked (payload : V)
  | unit

structure Pool (V : Type) where
  current : Meta V := {id := 1}
  rest : Queue Unit V := []
  seed : Seed := 0
  now : Nat := 0
  spent : Nat := 0
  next : Nat := 2
  newCell : Nat := 1
  cells : Cells.Store V := fun _ => none
  locks : List Nat := []
  log : List (Nat × Reply V) := []
  stop : Terminal V := .live

structure Answer (V : Type) where
  localStep : Raw.Advice
  allocation : Bool
  arg : Nat
  value : V
  replacement : V
  wrap : V → V → V

variable {V : Type}

def answer (s : Pool V) (v : Reply V) :=
  {s with log := (s.current.id,v)::s.log}

def record (s : Pool V) : Option V → Pool V
  | none => s
  | some v => answer s (.data v)

def replace (s : Pool V) (i : Nat) (f : Meta V → Meta V) : Pool V :=
  {s with rest := s.rest.map fun t =>
    if t.status.id = i then {t with status := f t.status} else t}

def remove (s : Pool V) (i : Nat) : Pool V :=
  {s with rest := s.rest.filter fun t => t.status.id != i}

def save (s : Pool V) (m : Meta V) : Pool V :=
  {s with rest := (⟨m,()⟩::s.rest).mergeSort fun a b => a.status.id ≤ b.status.id}

def invalid (s : Pool V) := {s with stop := .invalid}

/-- The sole-runnable fast path has the same seed, clock and active stack
    as reinsertion followed by a singleton draw. -/
def schedule (c : Codes V) (s : Pool V) : Pool V :=
  if !s.locks.isEmpty then invalid s else
  match pick s.seed s.rest with
  | none => {s with stop := .deadlock}
  | some p =>
    let t := if p.expiry.isSome then expire c p.task else p.task
    record {s with seed := p.seed, current := {t.status with wake := none},
                   rest := parked s.rest p, now := clock s.now p} t.status.wake

def finish (c : Codes V) (s : Pool V) (v : V) :=
  if s.current.id = 1 then {s with stop := .returned v,rest := []} else
  let done := {s.current with result := some v}
  let waiting := s.rest.find? fun t => t.status.wait == .join s.current.id
  schedule c (match waiting with
    | some j => replace s j.status.id (fun m => m.woken v)
    | none => if s.current.detached then s else save s done)

def liveOthers (s : Pool V) := s.rest.filter (fun t => t.status.result.isNone)

def spawn (s : Pool V) (request : Bool) :=
  if request && (liveOthers s).length + 1 < 4096 then
    answer {save s {id := s.next} with next := s.next+1} (.handle (some s.next))
  else answer s (.handle none)

theorem started (s : Pool V) (request : Bool) :
    (spawn s request).next = s.next+1 ↔
    request = true ∧ (liveOthers s).length+1 < 4096 := by
  simp [spawn]
  split <;> simp_all [answer,save]

def block (s : Pool V) (r : Meta V × Option V) :=
  record {s with current := r.1} r.2

def joinOrDetach (s : Pool V) (i : Nat) (join : Bool) :=
  match s.rest.find? (fun t => t.status.id == i) with
  | none => invalid s
  | some t =>
    match t.status.result with
    | some v => answer (remove s i) (if join then .data v else .unit)
    | none => if join then {s with current := {s.current with wait := .join i}}
              else answer (replace s i (fun m => {m with detached := true})) .unit

def unlock (s : Pool V) (v : V) :=
  match s.locks with
  | [] => invalid s
  | i::tail =>
    match Cells.unlock s.cells i v with
    | none => invalid s
    | some h => {s with cells := h,locks := tail}

def sync [DecidableEq V] (c : Codes V) (s : Pool V) (a : Answer V) (op : SyncOp) :=
  let i := a.arg
  match op with
  | .TaskJoin => joinOrDetach s i true
  | .TaskDetach => joinOrDetach s i false
  | .TaskCancel => answer (replace s i (cancel c)) .unit
  | .TaskYield => answer s .unit
  | .TaskPark => block s (park c s.now i s.current)
  | .TaskUnpark =>
    answer (if i = s.current.id then {s with current := {s.current with permit := true}}
            else replace s i (unpark c)) .unit
  | .TaskCurrent => answer s (.id s.current.id)
  | .TaskId => answer s (.id i)
  | .RuntimeWorkers => answer s (.id 1)
  | .MutexNew | .AtomicNew =>
    answer {s with cells := Cells.write s.cells s.newCell (some (some a.value)),
                   newCell := s.newCell+1} (.id s.newCell)
  | .MutexIntoInner | .AtomicIntoInner =>
    match Cells.take s.cells i with
    | none => invalid s
    | some (v,h) => answer {s with cells := h} (.data v)
  | _ =>
    let action : Tasks.Atomic (Reply V) V := match op with
      | .AtomicLoad => .load .data
      | .AtomicStore => .store a.value .unit
      | .AtomicSwap => .swap a.value .data
      | .AtomicCompareExchange => .compareExchange a.value a.replacement .data
      | _ => .fetchAddWrap a.value .data
    match Cells.atomic a.wrap s.cells i action with
    | none => invalid s
    | some (r,h) => answer {s with cells := h} r

def effect [DecidableEq V] (c : Codes V) (s : Pool V) (a : Answer V) : Op → Pool V
  | .ordinary => s
  | .spawn _ => spawn s a.allocation
  | .steady => answer {s with now := max s.now a.arg} (.data a.value)
  | .sleep r => block s (sleep c s.now a.arg r s.current)
  | .sync op => sync c s a op
  | .enterLock =>
    match Cells.lock s.cells a.arg with
    | none => {s with stop := if (s.cells a.arg).isSome then .deadlock else .invalid}
    | some (v,h) => answer {s with cells := h,locks := a.arg::s.locks} (.locked v)

def transit [DecidableEq V] (c : Codes V) (s : Pool V) (a : Answer V) (op : Op)
    (status : Raw.Status) (mark : Raw.Mark) : Pool V :=
  match status with
  | .abort why => {s with stop := .fault why}
  | .returned => finish c s a.value
  | .running => effect c s a op
  | .switched =>
    let t := match mark with
      | .wait => s
      | .ret => unlock s a.value
      | _ => effect c s a op
    match t.stop with
    | .live => schedule c (save t t.current)
    | _ => t

theorem entry [DecidableEq V] (c : Codes V) (s : Pool V) (a : Answer V)
    (op : Op) (mark : Raw.Mark) (main : s.current.id = 1) :
    (transit c s a op .returned mark).stop = .returned a.value ∧
    (transit c s a op .returned mark).rest = [] := by
  simp [transit,finish,main]

theorem fault [DecidableEq V] (c : Codes V) (s : Pool V) (a : Answer V)
    (op : Op) (mark : Raw.Mark) (why : Raw.Trap) :
    (transit c s a op (.abort why) mark).stop = .fault why := rfl

theorem scheduleReady (c : Codes V) (s : Pool V) (clear : s.locks = [])
    (p : Pick Unit V) (ok : pick s.seed s.rest = some p) :
    Active (schedule c s).current ∧ s.now ≤ (schedule c s).now ∧
    (schedule c s).seed = p.seed ∧ (schedule c s).rest = parked s.rest p := by
  have h := dispatch s.seed s.rest p ok c (fun _ _ => ()) s.now
  simp only [schedule,clear,List.isEmpty_nil,Bool.not_true,Bool.false_eq_true,↓reduceIte,ok]
  unfold record
  split <;> exact ⟨h.1,h.2.2.1,rfl,rfl⟩

theorem deadlock (c : Codes V) (s : Pool V) (clear : s.locks = []) (live : s.stop = .live) :
    (schedule c s).stop = .deadlock ↔ Stalled s.rest := by
  rw [← blockedIff s.seed]
  simp [schedule,clear]
  cases pick s.seed s.rest with
  | none => simp
  | some p => simp [record]; split <;> simp [answer,live]

#print axioms started
#print axioms entry
#print axioms fault
#print axioms scheduleReady
#print axioms deadlock
end Makoto.S1.Cooperative.Network

