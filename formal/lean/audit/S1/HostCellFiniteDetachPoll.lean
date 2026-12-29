import HostCellFiniteDetachClose
import HostCellWorkerAction

/-! Close the listener, retain the actual reply and enter the wait
    loop. The scheduler supplies the loaded value on firing. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Detach
open Schema Raw.Full HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 5900000
set_option maxRecDepth 8192

def fetch (q : Start) : Bool :=
  match q.ctrl.live.stack,q.aux 17 with
  | .block w :: _,some (.shared (.atomic 2)) =>
    (Raw.machine.fetch w).any fun pair => decide (EchoCounter.recognize pair.1 = some .poll)
  | _,_ => false

def waitSites : List Nat := [65,66,67,67,0,67]

def shutdown (p : Schema.Program) (f : Func) (t : Start) : Option (Start × Start) := do
  let r ← priorClose p f t
  let g ← runPathAt budget p f waitSites r
  guard (g.ctrl.ticks == 125 && g.data.host.world.history == [.env,.env,.net,.net,.net] &&
    (store g).locals[44]? == some (number (status r) .I64) &&
    (store g).locals[45]? == some (number (status r) .I64) &&
    (store g).locals[22]? == some (EchoCounter.word 1))
  guard (EchoCounter.accepts p && fetch g && hole g 46 && hole g 47 &&
    !spent Raw.machine budget g.ctrl && (Raw.step Raw.machine p budget {} g.ctrl).status == .running &&
    (Raw.step Raw.machine p budget {} g.ctrl).state.ticks == 126)
  return (r,g)

def save (p : Schema.Program) (g : Start) : EchoCounter.K Start :=
  WorkerTurn.save g (Raw.step Raw.machine p budget {} g.ctrl).state g.data.host

def resume (p : Schema.Program) (g : Start) (x : Int) := save p g 46 (EchoCounter.word x)

def action (p : Schema.Program) (f : Func) (x : Start) : Act :=
  match turn p x with
  | some (_,t) =>
    match shutdown p f t with
    | some (_,g) => .atomic 2 3 (EchoCounter.op .poll (save p g))
    | none => .fault .invalid
  | none => .fault .invalid

variable {p : Schema.Program} {f : Func} {q h a z t r g : Start} {stop : Post.Config}

structure Pending (p : Schema.Program) (f : Func) (z t r g : Start) : Prop where
  close : Closing p f t r
  ran : ∀ o, RouteAt budget p f o waitSites r g
  tick : g.ctrl.ticks = 125
  history : g.data.host.world.history = [.env,.env,.net,.net,.net]
  statusSaved : (store g).locals[44]? = some (number (status r) .I64) ∧
    (store g).locals[45]? = some (number (status r) .I64)
  accepted : (store g).locals[22]? = some (EchoCounter.word 1)
  decoded : EchoCounter.accepts p = true
  load : ∃ w tail stmt next, g.ctrl.live.stack = .block w :: tail ∧
    Raw.machine.fetch w = some (stmt,next) ∧ g.aux 17 = some (.shared (.atomic 2)) ∧
    EchoCounter.recognize stmt = some .poll ∧
    EchoCounter.request (EchoCounter.refs .poll cells.mu cells.atom) 3 stmt (save p g) =
      some (action p f (back z childId))
  issued : action p f (back z childId) = .atomic 2 3 (EchoCounter.op .poll (save p g))
  room : spent Raw.machine budget g.ctrl = false
  go : (Raw.step Raw.machine p budget {} g.ctrl).status = .running
  after : (Raw.step Raw.machine p budget {} g.ctrl).state.ticks = 126
  frame : g.aux = fixed
  separate : Separate g
  free : hole g 46 = true ∧ hole g 47 = true

theorem prepared (init : Accepted p f q h a z)
    (out : turn p (back z childId) = some (stop,t))
    (ok : shutdown p f t = some (r,g)) : Pending p f z t r g := by
  have issued : action p f (back z childId) = .atomic 2 3 (EchoCounter.op .poll (save p g)) := by
    unfold action
    rw [out]
    dsimp only
    rw [ok]
  simp only [shutdown,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨r,loc,g,ran,_,⟨⟨⟨⟨tick,history⟩,saved⟩,copied⟩,count⟩,_,
    ⟨⟨⟨⟨⟨⟨cert,site⟩,dest⟩,cmp⟩,room⟩,go⟩,after⟩,rfl,rfl⟩ := ok
  have close := closing init (detached init out) loc
  have route := tracedAt close.frame close.separate ran
  obtain ⟨_,free,aux,_⟩ := (route grant).result
  refine ⟨close,route,tick,history,⟨saved,copied⟩,count,cert,?_,issued,room,go,after,
    aux.trans close.frame,free,dest,cmp⟩
  unfold fetch at site
  split at site <;> try contradiction
  rename_i w tail stack held
  simp only [Option.any_eq_true,Prod.exists,decide_eq_true_eq] at site
  obtain ⟨stmt,next,read,recognized⟩ := site
  refine ⟨w,tail,stmt,next,stack,read,held,recognized,?_⟩
  have res : EchoCounter.resolve (EchoCounter.refs .poll cells.mu cells.atom) 3 stmt =
      some (.poll,2) := EchoCounter.identified recognized cells.mu 3 (by decide : 0 < 2)
  rw [issued,EchoCounter.request,res]
  rfl

private theorem writable {i : Nat} (free : hole g i = true) : EchoCounter.writable (store g) i :=
  ⟨_,beq_iff_eq.mp (Bool.and_eq_true_iff.mp free).1,by
    simp [Raw.Full.empty,Raw.Full.Value.owners,Raw.Full.Kind.owns]⟩

theorem Pending.installed (pending : Pending p f z t r g) (x : Int) :
    let node := resume p g x
    Raw.Full.assign (store g) ⟨46,[]⟩ (EchoCounter.word x) = some (store node) ∧
      (store node).locals[46]? = some (EchoCounter.word x) ∧
      (store node).locals[22]? = some (EchoCounter.word 1) ∧
      EchoCounter.decision f (store g) x = .ok (decide (x ≥ 1)) ∧
      node.aux = fixed ∧ Separate node := by
  intro node
  have free := writable pending.free.1
  obtain ⟨saved,read,other⟩ := EchoCounter.installed free (EchoCounter.wordLive x)
  refine ⟨saved,read,(other 22 (by decide)).trans pending.accepted,
    EchoCounter.guardResult f x pending.accepted free (writable pending.free.2),
    pending.frame,fun i live => ?_⟩
  have ne : i ≠ 46 := by
    rintro rfl
    change (g.aux 46).isSome = true at live
    rw [pending.frame] at live
    contradiction
  exact (other i ne).trans (pending.separate i live)

#print axioms prepared
#print axioms Pending.installed
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Detach
