import EchoPoolRun

/-! Extend the projection past the selected worker's reports. The earlier
    machine has no atomic dispatches on its supported prefix. Transport
    those steps to the same task and cell tables with the U64 adder and
    the close, detach, notify, and poll continuations installed. -/
namespace Makoto.S1.HostLive.StaticFlow.Worker.Joint
open Schema Raw Full Goal Tasks Tasks.Rights
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

abbrev Snap := HostSpawn.Snapshot

structure Tail where
  parent : Func
  poll : Store
  atomic : EchoCounter.Site → Stmt
  socketStatus : Int
  listenerStatus : Int

def blocked (_ : Node) : Action := .fault ⟨10,76,"outside selected segment",1⟩

def set (q : Snap) (n : Nat) (x : S1.Value) : Snap :=
  {q with slots := setSlot q.slots n (some x)}

def save (q : Snap) (phase : Phase) (dst : Nat) (v : Full.Value) : Node :=
  match v with
  | .node (.number x .U64) [] => ⟨set q dst (.num .u64 x),phase⟩
  | _ => ⟨q,phase⟩

def atomic (ctx : Context) (a : Tail) (n : Node) (site : EchoCounter.Site) : Action :=
  let c := ctx.cells
  let slots := EchoCounter.refs site c.mu c.atom
  (EchoCounter.request slots c.counterTag (a.atomic site)
    (save n.snapshot n.phase)).getD (blocked n)

def replied (q : Snap) (dst : Nat) (code : Int) : Snap := set q dst (.num .i64 code)
def closed (q : Snap) : Snap := {q with slots := setSlot (setSlot q.slots 2 none) 1 none}

def finishChild (ctx : Context) (a : Tail) (q : Snap) : Action :=
  match q.slots 1,q.slots 33,q.slots 35 with
  | none,_,_ => .ret Full.unit
  | _,none,_ => .host (· = number a.socketStatus .I64)
      (fun _ => ⟨replied q 33 a.socketStatus,.reports []⟩)
  | _,_,none => atomic ctx a ⟨q,.reports []⟩ .service
  | _,_,_ => .host (· = Full.unit) (fun _ => ⟨closed q,.reports []⟩)

def finishMain (ctx : Context) (a : Tail) (q : Snap) : Action :=
  match q.slots 35,q.slots 44,q.slots 46 with
  | some _,_,_ =>
    match EchoDetach.run ctx.program q with
    | some (some _,dest) => .next ⟨dest,.parent⟩
    | _ => blocked ⟨q,.parent⟩
  | none,none,_ => .host (· = number a.listenerStatus .I64)
      (fun _ => ⟨replied q 44 a.listenerStatus,.parent⟩)
  | none,_,none => atomic ctx a ⟨q,.parent⟩ .poll
  | none,_,some (.num .u64 z) =>
    match EchoCounter.decision a.parent a.poll z with
    | .ok true => .ret (number 0 .U8)
    | _ => blocked ⟨q,.parent⟩
  | _,_,_ => blocked ⟨q,.parent⟩

def finishAt (ctx : Context) (a : Tail) : Node → Action
  | ⟨q,.parent⟩ => finishMain ctx a q
  | ⟨q,.reports []⟩ => finishChild ctx a q
  | n => blocked n

def service (ctx : Context) (a : Tail) : Driver :=
  {machine {ctx with rest := finishAt ctx a} with wrap := fun _ => AtomicWords.add}

variable {ctx : Context} {a : Tail} {r u : Pool} {t i : Nat} {n : Node}

private theorem dispatch (a : Tail) (ran : Fire (machine {ctx with rest := blocked}) r i t
    ((machine {ctx with rest := blocked}).dispatch n) (.running u)) :
    Fire (service ctx a) r i t ((service ctx a).dispatch n) (.running u) := by
  rcases n with ⟨q,phase⟩
  cases phase with
  | spawn =>
    simp only [service,machine] at ran ⊢
    split at ran
    · cases ran
    · cases ran with
      | spawnNo => exact .spawnNo
      | spawnYes => exact .spawnYes
  | parent => cases ran
  | enter =>
    simp only [service,machine] at ran ⊢
    split at ran
    · cases ran
    · cases ran
      exact .next
  | reports es =>
    cases es with
    | nil => cases ran
    | cons e tail =>
      simp only [service,machine,posting] at ran ⊢
      split at ran
      · cases ran
      · cases ran with
        | withLock cell body => exact .withLock cell body

theorem transfer (a : Tail)
    (trace : Reachable (machine {ctx with rest := blocked}) (.running r) (.running u)) :
    Reachable (service ctx a) (.running r) (.running u) := by
  generalize eq : State.running u = z at trace
  induction trace generalizing u with
  | refl =>
    cases eq
    exact .refl
  | @step before after prior step ih =>
    subst after
    cases step with
    | schedule live ran => exact .step (ih rfl) (.schedule live (dispatch a ran))

theorem issued (ctx : Context) (a : Tail) (n : Node) (site : EchoCounter.Site)
    (recognized : EchoCounter.recognize (a.atomic site) = some site) :
    atomic ctx a n site = .atomic ctx.cells.counterId ctx.cells.counterTag
      (EchoCounter.op site (save n.snapshot n.phase)) := by
  have read := EchoCounter.identified recognized ctx.cells.mu ctx.cells.counterTag ctx.cells.legal.2.1
  simp only [atomic,EchoCounter.request,EchoParent.Cells.atom,read]
  rfl

#print axioms transfer
#print axioms issued
end Makoto.S1.HostLive.StaticFlow.Worker.Joint
