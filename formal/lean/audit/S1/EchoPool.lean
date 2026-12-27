import EchoWorkerChoice
import EchoWorkerObserve

/-! One task table for the spawn, the closure transfer and a stream of
    lock publications. The event list is a projection of the worker's
    network run, not an instruction counter. Earlier or later dispatches
    are parameters. Only the selected segment is claimed here. -/
namespace Makoto.S1.HostLive.StaticFlow.Worker.Joint
open Schema Raw Full Goal Capture Tasks Tasks.Rights
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

inductive Phase
  | spawn
  | parent
  | enter
  | reports (pending : List Event)

structure Node where
  snapshot : HostSpawn.Snapshot
  phase : Phase

abbrev Pool := Tasks.Pool Node EchoLock.V
abbrev Action := Tasks.Action Node EchoLock.V S1.Fault
abbrev Driver := Tasks.Machine Node EchoLock.V S1.Fault
abbrev Tape := List (Tasks.Selection.Input EchoLock.V)
def owns (q : Node) := HostSpawn.permits q.snapshot

structure Context where
  program : Schema.Program
  op : Stmt
  cells : EchoParent.Cells
  events : List Event
  budget : Budget
  fuel : Nat
  rest : Node → Action

def handoff (p : Schema.Program) (q : HostSpawn.Snapshot) : Option HostSpawn.Snapshot := do
  let g ← p.fns[14]?
  let [⟨.Call none (.Fn 7) args [],_,_⟩,⟨.Return none,_,_⟩] ← g.body | none
  let (moved,_) ← Closure.relay q.slots args
  return {q with slots := moved}

def posting (ctx : Context) (q : HostSpawn.Snapshot) (e : Event) (tail : List Event) : Action :=
  let c := ctx.cells
  let frame := EchoLockStep.worker c.mutexId c.counterId c.counterTag e.store
  match EchoLock.capture ctx.program ctx.op frame with
  | none => .fault ⟨7,47,"record capture",1⟩
  | some req =>
    let call := EchoLock.call ctx.program ctx.budget ctx.fuel req frame
    .withLock req.id 2 ⟨call.body,call.requires,call.ensures,fun _ => ⟨q,.reports tail⟩⟩

def machine (ctx : Context) : Driver where
  wrap _ x _ := x
  dispatch n :=
    match n.phase with
    | .spawn =>
      match EchoSpawn.prepare ctx.program n.snapshot ctx.cells.counterTag with
      | none => .fault ⟨10,54,"spawn operands",1⟩
      | some a =>
        let req := EchoSpawn.request n.snapshot a
        .spawn req.tag ⟨HostSpawn.worker req,.enter⟩
          (fun i => ⟨HostSpawn.reply n.snapshot req i,.parent⟩)
    | .enter =>
      match handoff ctx.program n.snapshot with
      | none => .fault ⟨14,0,"closure operands",1⟩
      | some q => .next ⟨q,.reports ctx.events⟩
    | .reports (e::es) => posting ctx n.snapshot e es
    | _ => ctx.rest n

variable {ctx : Context} {r : Pool} {up : Store} {fd parent : Int}
    {root : Tag} {spec : Tasks.Spec Node EchoLock.V}

def start (c : EchoParent.Cells) (fd parent : Int) : Node := ⟨c.parent fd parent,.spawn⟩
def child (c : EchoParent.Cells) (fd parent : Int) : Node := ⟨c.worker fd parent,.enter⟩
def back (c : EchoParent.Cells) (fd parent : Int) (i : TaskId) : Node :=
  let q := c.parent fd parent
  ⟨HostSpawn.reply q (EchoSpawn.request q (c.args fd parent)) (some i),.parent⟩

def launched (r : Pool) (c : EchoParent.Cells) (fd parent : Int) : Pool :=
  Rights.fork r mainId 10 (back c fd parent r.tasks.next) 14 (child c fd parent)

theorem launch (fork : EchoParent.Fork ctx.program ctx.cells fd parent up)
    (good : Good owns r) (valid : r.Valid spec root)
    (live : r.tasks.read mainId = some (.live 10 (start ctx.cells fd parent))) :
    let out := launched r ctx.cells fd parent
    let m := machine ctx
    Selection.Permitted m r mainId {grant := true} ∧
    Selection.select m r mainId {grant := true} = some out ∧
    Good owns out ∧ out.cells = r.cells ∧
    out.tasks.read mainId = some (.live 10 (back ctx.cells fd parent r.tasks.next)) ∧
    out.tasks.read r.tasks.next = some (.live 14 (child ctx.cells fd parent)) ∧
    mainId ≠ r.tasks.next ∧
    (back ctx.cells fd parent r.tasks.next).snapshot.slots 35 =
      some (.optional (some (.task r.tasks.next))) := by
  let q := ctx.cells.parent fd parent
  let a := ctx.cells.args fd parent
  let req := EchoSpawn.request q a
  have operands : EchoSpawn.prepare ctx.program q ctx.cells.counterTag = some a := fork.ready.1
  have action : (machine ctx).dispatch (start ctx.cells fd parent) =
      .spawn 14 (child ctx.cells fd parent)
        (fun id => ⟨HostSpawn.reply q req id,.parent⟩) := by
    change (match EchoSpawn.prepare ctx.program q ctx.cells.counterTag with
      | none => _
      | some a => _) = _
    rw [operands]
    rfl
  have permit : Selection.Permitted (machine ctx) r mainId {grant := true} := by
    intro t x read
    rw [live] at read
    cases read
    rw [action]
    exact trivial
  have selected : Selection.select (machine ctx) r mainId {grant := true} =
      some (launched r ctx.cells fd parent) := by
    simp only [Selection.select,live,action]
    rfl
  have ne := Nat.ne_of_lt (valid.tasks.2 _ _ live).1.2
  have copies : req.copies ⊆ q.grants.cells := List.Subset.refl _
  let carrier : Tasks.Machine HostSpawn.Snapshot Nat Nat :=
    ⟨fun _ => .fault 0, fun _ x _ => x⟩
  have allowed := (HostSpawn.transfer (q := q) (a := req) carrier).mpr copies
  have fresh : ∀ t, ¬HostSpawn.permits q (.worker r.tasks.next t) := by
    intro t right
    exact good.freshTask valid 14 mainId _ ⟨_,_,live,right⟩ rfl
  obtain ⟨new,separate⟩ := allowed.2.2 r.tasks.next fresh
  refine ⟨permit,selected,?_,rfl,?_,?_,ne,(EchoSpawn.resumed operands _).2.1⟩
  · exact good.spawn (dest := back ctx.cells fd parent r.tasks.next)
      (child := child ctx.cells fd parent) valid live allowed.2.1 new separate
  · simp [launched,Rights.fork,Tasks.Pool.resume,Table.push,Table.put,ne]
  · simp [launched,Rights.fork,Tasks.Pool.resume,Table.push,Table.put]

theorem entered (closure : EchoClosure.check ctx.program = true)
    (good : Good owns r) {i : TaskId}
    (live : r.tasks.read i = some (.live 14 (child ctx.cells fd parent))) :
    let node : Node := ⟨ctx.cells.worker fd parent,.reports ctx.events⟩
    let out := r.resume i 14 node
    Selection.Permitted (machine ctx) r i {} ∧
    Selection.select (machine ctx) r i {} = some out ∧
    Good owns out ∧ out.tasks.read i = some (.live 14 node) := by
  obtain ⟨f,g,args,x,y,fn,_,_,body,_,_,relay,_⟩ :=
    EchoClosure.forward (m := ctx.cells.mu) (a := ctx.cells.atom) closure rfl rfl fd parent
  have opening : handoff ctx.program (ctx.cells.worker fd parent) =
      some (ctx.cells.worker fd parent) := by
    simp [handoff,fn,body,EchoClosure.callBody,EchoParent.Cells.worker,relay]
  have issued : (machine ctx).dispatch (child ctx.cells fd parent) =
      .next ⟨ctx.cells.worker fd parent,.reports ctx.events⟩ := by
    simp [machine,child,opening]
  refine ⟨?_,?_,good.resume live (fun _ h => h),?_⟩
  · intro tag q h
    rw [live] at h
    cases h
    rw [issued]
    exact trivial
  · simp only [Selection.select,live,issued]
    rfl
  · simp [Tasks.Pool.resume,Table.put]

#print axioms launch
#print axioms entered
end Makoto.S1.HostLive.StaticFlow.Worker.Joint
