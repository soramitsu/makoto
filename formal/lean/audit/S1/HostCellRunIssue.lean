import HostCellRunBytes

/-! At the parent's first cutoff, specialize the continuation to the
    granted fork. Only a checked detach and a new accept can produce
    the next spawn. Continue to use the worker's own original budget. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Again
open Schema Raw.Full HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

def issue (p : Schema.Program) (o : Heap.Oracle) (q : Start) : Option (Start × Start) := do
  guard (q.ctrl.ticks == 64 && Post.here q.ctrl.live.stack == some 59)
  let parent ← Post.extraPart p (some 2) q
  let f ← p.fns[10]?
  let (next,z) ← resume p f parent
  let src ← parentSlots next
  let (n,one) ← EchoShared.putCopy o next.data.next 12 31 32 src.slots
  let (m,two) ← EchoShared.putCopy o n 17 33 34 one
  guard (m == next.data.next)
  let req ← HostSpawn.Decoded.request f {src with slots := two} 35 14 EchoParent.captures
  let worker ← materialize p z req
  return (z,worker)

def extend (p : Schema.Program) (o : Heap.Oracle) (q : Start) : Act → Act
  | .fault .limit => match issue p o q with
    | some (z,child) => .spawn 14 child (back z)
    | none => .fault .limit
  | act => act

def host (p : Schema.Program) (o : Heap.Oracle) : Mutex.Machine :=
  {Decision.host p o with dispatch := fun q => extend p o q ((Decision.host p o).dispatch q)}

variable {p : Schema.Program} {o : Heap.Oracle} {a u : Table} {q : Start} {act : Act}
    {z child launch next last worker header : Start} {s : Chain} {stop final : Fuel.Ctrl}
    {f : Func} {out : Goal.Out}

private theorem fire {i tag : Nat} (step : Tasks.Fire (Decision.host p o) a i tag act (.running u)) :
    Tasks.Fire (host p o) a i tag (extend p o q act) (.running u) := by
  cases step with
  | next => exact .next
  | host a => exact .host a
  | finish a => exact .finish a
  | spawnNo => exact .spawnNo
  | spawnYes => exact .spawnYes
  | join a => exact .join a
  | newCell => exact .newCell
  | intoInner a => exact .intoInner a
  | withLock a b => exact .withLock a b
  | atomic a => exact .atomic a

theorem liftRun (ok : Tasks.Reachable (Decision.host p o) (.running a) (.running u)) :
    Tasks.Reachable (host p o) (.running a) (.running u) := by
  generalize eq : Tasks.State.running u = t at ok
  induction ok generalizing u with
  | refl => cases eq; exact .refl
  | step prior move ih =>
    cases eq
    cases move with
    | schedule live action => exact .step (ih rfl) (.schedule live (fire action))

theorem issued [Goal.Meaning] (h : Scheduled p o s header launch z child)
    {g : Func} (entry : EchoParent.Launch.inspect p = some (g,out))
    (fn : p.fns[10]? = some f)
    (post : Post.FromSpawn p o s (resultPool (incoming s o launch) z child true) z (some 2) stop final)
    (ran : resume p f (Post.continued z (some 2) final) = some (next,last))
    (second : Second p f o (Post.continued z (some 2) final) next last)
    (born : Child.spawn p root.budget last cells 1 0 = some worker) :
    (host p o).dispatch (Post.suspended z (some 2) stop) = .spawn 14 worker (back last) := by
  obtain ⟨_,fork,delivered⟩ := h.approach.links entry
  have eq := Option.some.inj (fn.symm.trans delivered.source)
  subst g
  have slots : next.aux = fixed := second.ordinary.result.2.2.1
  have snapshot : parentSlots next = some (cells.parent 1 0) := by
    simp only [parentSlots,second.socket,second.accepted.parent]
    change some (attach next 1 0) = _
    simp only [attach,slots]
    rfl
  obtain ⟨_,one,two,_⟩ := fork.clonedArgs o next.data.next
  have copied : HostSpawn.Decoded.request f {cells.parent 1 0 with slots := (cells.cloned 1 0).slots}
      35 14 EchoParent.captures = some request54 := fork.dispatch delivered.source
  have made : materialize p last request54 = some worker := born
  have ticks : (Post.suspended z (some 2) stop).ctrl.ticks = 64 := post.path.ticks
  have site : Post.here (Post.suspended z (some 2) stop).ctrl.live.stack = some 59 := post.path.blocked
  have ready : issue p o (Post.suspended z (some 2) stop) = some (last,worker) := by
    simp [issue,ticks,site,post.extra,fn,ran,snapshot,one,two,copied,made,guard]
  have prior : (Decision.host p o).dispatch (Post.suspended z (some 2) stop) = .fault .limit :=
    Choices.cutoff (z := z) post.path
  simp only [host,prior,extend,ready]

#print axioms liftRun
#print axioms issued
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Again
