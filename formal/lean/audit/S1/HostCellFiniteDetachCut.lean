import HostCellFiniteDetachPoll
import HostCellFiniteBytes

/-! The scheduler supplies the old word once. Save that result across
    the comparison and the branch. At 128 ticks even a completed worker
    leaves the break unexecuted. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Detach
open Schema Raw.Full HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 5900000
set_option maxRecDepth 8192

def compareSites : List Nat := [69,70]

def tailSites (q : Start) : List Nat :=
  if place Raw.machine q.ctrl.live.stack == 0 then [0] else []

def branch (p : Schema.Program) (f : Func) (node : Start) : Option (Start × Start) := do
  let t ← runPathAt budget p f compareSites node
  let u ← runPathAt budget p f (tailSites t) t
  guard (u.ctrl.ticks == 128 && spent Raw.machine budget u.ctrl &&
    (Raw.step Raw.machine p budget {} u.ctrl).status == .abort .steps)
  return (t,u)

def finish (p : Schema.Program) (f : Func) (node : Start) : Act :=
  match branch p f node with
  | some _ => .fault .limit
  | none => .fault .invalid

def target (done : Bool) : Nat × StmtKind :=
  if done then (71,.Break 0)
  else (72,.Call (some 48) (.Fn 37) [.Value (.Const (.Int "18446744073709551615" .U64))] [])

def blocked (u : Start) (done : Bool) : Bool :=
  match u.ctrl.live.stack with
  | .block w :: _ =>
    match done,Raw.machine.fetch w with
    | true,some (⟨.Break 0,71,_⟩,_) => true
    | false,some (⟨.Call (some 48) (.Fn 37)
        [.Value (.Const (.Int "18446744073709551615" .U64))] [],72,_⟩,_) => true
    | _,_ => false
  | _ => false

def cut (p : Schema.Program) (f : Func) (g : Start) (x : Int) : Option (Start × Start) := do
  let node := resume p g x
  guard (pending p node && place Raw.machine node.ctrl.live.stack == 69)
  let (t,u) ← branch p f node
  guard ((store u).locals[46]? == some (EchoCounter.word x) &&
    (store u).locals[47]? == some (bit (decide (x ≥ 1))) && blocked u (decide (x ≥ 1)) &&
    u.data.host.world.history == [.env,.env,.net,.net,.net])
  return (t,u)

variable {p : Schema.Program} {f : Func} {z t r g a u : Start} {x : Int}

structure Cutoff (p : Schema.Program) (f : Func) (g : Start) (x : Int) (a u : Start) : Prop where
  due : pending p (resume p g x) = true
  atCompare : place Raw.machine (resume p g x).ctrl.live.stack = 69
  first : ∀ o, RouteAt budget p f o compareSites (resume p g x) a
  pop : ∀ o, RouteAt budget p f o (tailSites a) a u
  code : ∃ w rest loc next, u.ctrl.live.stack = .block w :: rest ∧
    Raw.machine.fetch w = some (⟨(target (decide (x ≥ 1))).2,(target (decide (x ≥ 1))).1,loc⟩,next)
  slot : (store u).locals[46]? = some (EchoCounter.word x)
  decision : EchoCounter.decision f (store g) x = .ok (decide (x ≥ 1))
  flag : (store u).locals[47]? = some (bit (decide (x ≥ 1)))
  stopped : u.ctrl.ticks = 128 ∧ spent Raw.machine budget u.ctrl = true
  rejected : (Raw.step Raw.machine p budget {} u.ctrl).status = .abort .steps
  history : u.data.host.world.history = [.env,.env,.net,.net,.net]
  limit : finish p f (resume p g x) = .fault .limit

theorem cutoff (h : Pending p f z t r g)
    (ok : cut p f g x = some (a,u)) : Cutoff p f g x a u := by
  simp only [cut,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Bool.and_eq_true,beq_iff_eq,Option.pure_def,Option.some.injEq,Prod.exists,Prod.mk.injEq] at ok
  obtain ⟨_,⟨due,atCompare⟩,a,u,path,_,⟨⟨⟨slot,flag⟩,point⟩,history⟩,rfl,rfl⟩ := ok
  have limit : finish p f (resume p g x) = .fault .limit := by unfold finish; rw [path]
  simp only [branch,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Bool.and_eq_true,beq_iff_eq,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at path
  obtain ⟨_,start,_,pop,_,⟨stop,rejected⟩,rfl,rfl⟩ := path
  obtain ⟨_,_,_,decision,frame,free⟩ := h.installed x
  have first := tracedAt frame free start
  obtain ⟨_,sep,aux,_⟩ := (first grant).result
  refine ⟨due,atCompare,first,tracedAt (aux.trans frame) sep pop,?_,slot,
    decision,flag,stop,rejected,history,limit⟩
  unfold blocked at point
  split at point <;> try contradiction
  rename_i w rest stack
  split at point <;> try contradiction
  · rename_i loc next done ok
    exact ⟨w,rest,loc,next,stack,by rw [done];exact ok⟩
  · rename_i loc next done ok
    exact ⟨w,rest,loc,next,stack,by rw [done];exact ok⟩

#print axioms cutoff
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Detach
