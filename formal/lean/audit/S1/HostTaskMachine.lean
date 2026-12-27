import HostHeapContracts
import TaskProgress

/-! Suspend a task across a call of decoded Core. Each time the
    scheduler selects the task it can perform one driver transition
    or one interpreter step. The owner of the continuation retains
    its rights until the result is delivered. -/
namespace Makoto.S1.HostReserve.VC.Scheduled
open Schema Raw.Full HostLive HostBox
open Tasks.Rights
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

variable {Q V : Type} {p : Schema.Program} {obs : Obs} {q : Q} {tag : Tasks.Tag}

abbrev Control := Raw.Config Raw.Window

inductive Answer where
  | limit
  | returned (control : Control) (memory : State) (value : Raw.Full.Value)

inductive Frame (Q : Type) where
  | task (q : Q)
  | active (q : Q) (f : Func) (b : Raw.Budget) (fuel : Nat) (c : Control) (s : State)
  | delivered (q : Q) (answer : Answer)
  | failed (why : Raw.Full.Fault)

inductive Command (Q V : Type) where
  | schedule (action : Tasks.Action Q V Raw.Full.Fault)
  | call (a : Input)

structure Driver (Q V : Type) (obs : Obs) where
  issue : Q → Command Q V
  resume : Q → Answer → Q
  wrap : Tasks.Tag → V → V → V
  sample : V → Bool × Machine.Choice obs
  covers : Function.Surjective sample

def suspendAtomic : Tasks.Atomic Q V → Tasks.Atomic (Frame Q) V
  | .load k => .load (.task ∘ k)
  | .store v q => .store v (.task q)
  | .swap v k => .swap v (.task ∘ k)
  | .compareExchange e v k => .compareExchange e v (.task ∘ k)
  | .fetchAddWrap v k => .fetchAddWrap v (.task ∘ k)

def suspend : Tasks.Action Q V Raw.Full.Fault → Tasks.Action (Frame Q) V Raw.Full.Fault
  | .next q => .next (.task q)
  | .host ok k => .host ok (.task ∘ k)
  | .fault why => .fault why
  | .ret v => .ret v
  | .spawn t child k => .spawn t (.task child) (.task ∘ k)
  | .join i t k => .join i t (.task ∘ k)
  | .newCell c k => .newCell c (.task ∘ k)
  | .intoInner i kind t k => .intoInner i kind t (.task ∘ k)
  | .withLock i t op =>
    .withLock i t ⟨op.body,op.requires,op.ensures,.task ∘ op.resume⟩
  | .atomic i t op => .atomic i t (suspendAtomic op)

def start (p : Schema.Program) (q : Q) (a : Input) : Frame Q :=
  if a.budget.depth = 0 then .delivered q .limit else
  match Machine.VC.initial p a.fid a.args with
  | none => .failed .invalid
  | some (f,c,store) => .active q f a.budget a.fuel c (boot a f store)

def update (p : Schema.Program) (q : Q) (f : Func) (b : Raw.Budget) (n : Nat)
    (c : Control) : X Change → Frame Q
  | .error why => if why = .limit then .delivered q .limit else .failed why
  | .ok d =>
    let e := Raw.step Raw.machine p b d.advice c
    if Calls.shape p d.data.calls then
      match e.status,d.result with
      | .running,none => .active q f b n e.state d.data
      | .returned,some v =>
        if Calls.finish p d.data.calls v then
          .delivered q (.returned e.state {d.data with stock := []} v)
        else .failed .invalid
      | _,_ => .failed .trapped
    else .failed .invalid

def dispatch (p : Schema.Program) (D : Driver Q V obs) :
    Frame Q → Tasks.Action (Frame Q) V Raw.Full.Fault
  | .task q =>
    match D.issue q with
    | .schedule a => suspend a
    | .call a => .next (start p q a)
  | .failed why => .fault why
  | .delivered q r => .next (.task (D.resume q r))
  | .active q _ _ 0 _ _ => .next (.delivered q .limit)
  | .active q f b (n+1) c s =>
    if spent Raw.machine b c then .next (.delivered q .limit) else
    .host (fun _ => True) fun x =>
      let (bit,reply) := D.sample x
      update p q f b n c (select (operation Raw.machine p f s c.live.stack) bit reply)

def machine (p : Schema.Program) (D : Driver Q V obs) : Tasks.Machine (Frame Q) V Raw.Full.Fault :=
  ⟨dispatch p D,D.wrap⟩

def rights (R : RightsOf Q) : RightsOf (Frame Q)
  | .task q | .active q .. | .delivered q _ => R q
  | .failed _ => fun _ => False

structure Spec (Q V : Type) extends Tasks.Spec Q V where
  permits : RightsOf Q

variable {D : Driver Q V obs} {S : Spec Q V} {f : Func} {b : Raw.Budget}
  {c : Control} {s : State} {n : Nat} {limit : Bool}

def allowed (D : Driver Q V obs) (S : Spec Q V) (tag : Tasks.Tag) (q : Q) (r : Answer) :=
  S.frame tag (D.resume q r) ∧ Keep S.permits q (D.resume q r)

def post (D : Driver Q V obs) (S : Spec Q V) (tag : Tasks.Tag) (q : Q) : Contract :=
  fun _ _ c s v => allowed D S tag q (.returned c s v)

def ready (p : Schema.Program) (D : Driver Q V obs) (S : Spec Q V)
    (tag : Tasks.Tag) (q : Q) (a : Input) :=
  ∃ limit, (limit = true → allowed D S tag q .limit) ∧
    conditions p a obs limit (Bound.visiblePost (post D S tag q))

def holds (p : Schema.Program) (D : Driver Q V obs) (S : Spec Q V)
    (tag : Tasks.Tag) : Frame Q → Prop
  | .task q => S.frame tag q
  | .delivered q r => allowed D S tag q r
  | .failed _ => False
  | .active q f b n c s => ∃ limit, (limit = true → allowed D S tag q .limit) ∧
    generate Raw.machine p f obs b limit (Bound.visiblePost (post D S tag q) p f) n c s

def spec (p : Schema.Program) (D : Driver Q V obs) (S : Spec Q V) : Tasks.Spec (Frame Q) V :=
  ⟨holds p D S,S.result,S.cell⟩

end Makoto.S1.HostReserve.VC.Scheduled
