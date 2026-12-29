import HostCellRelayStore
import HostCellStep

/-! Build a fresh scheduled closure from a checked spawn request.
    The closure calls a unit worker once. The worker takes the whole
    handle table. Only the scalar projection remains on the call stack. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Relay
open Schema Raw.Full Raw.Full.Goal Raw.Full.ThreadQuestions SharedCells Closure
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

def admissible (p : Schema.Program) (a : HostSpawn.Request) (n dst : Nat)
    (xs : List Slot) (b : Raw.Budget) : Bool :=
  checked xs && received a n xs && Closure.accepts p a.tag dst (xs.map Slot.ty) &&
    (p.fns[dst]?).any (FixedSlots.check p) && decide (0 < b.steps ∧ 1 < b.depth)

def holds (xs : List Slot) : S1.Frame := fun i => (table xs i).map wrapped

def code (dst : Nat) (args : List Arg) (x y : Span) : Raw.Block :=
  [⟨.Call none (.Fn dst) args [],0,x⟩,⟨.Return none,1,y⟩]

def caller (src dst : Nat) (args : List Arg) (x y : Span) (pc : Nat) : Raw.Frame Raw.Window :=
  ⟨src,[.block ⟨code dst args x y,pc⟩],false,false⟩

variable {obs : Machine.Obs}

def initial (m : Node obs) (b : Raw.Budget) (src : Nat) (xs : List Slot)
    (ctrl : Raw.Config Raw.Window) : Node obs :=
  let live : Calls.Act := ⟨src,ordinary xs xs.length,[],[],none⟩
  ⟨ctrl,{m.data with host := {m.data.host with
    calls := ⟨live,m.data.host.calls.input,[],b.depth-1⟩}},holds xs⟩

def forward (q : Node obs) (dst width : Nat) (xs : List Slot) (ctrl : Raw.Config Raw.Window) :
    Node obs :=
  let s := q.data.host.calls
  let live : Calls.Act := ⟨dst,ordinary xs width,[],[],none⟩
  ⟨ctrl,{q.data with host := {q.data.host with
    calls := ⟨live,s.input,[s.live],s.room-1⟩}},holds xs⟩

def run (p : Schema.Program) (a : HostSpawn.Request) (n dst : Nat) (xs : List Slot)
    (b : Raw.Budget) (m : Node obs) : Option (Node obs × Node obs) := do
  guard (admissible p a n dst xs b)
  let g ← p.fns[dst]?
  let c ← Raw.beginAt Raw.machine p a.tag
  let ⟨.call,.running,t⟩ := Raw.step Raw.machine p b {} c | none
  let child := initial m b a.tag xs c
  return (child,forward child dst g.locals.length xs t)

/-- The child and worker use one and the same set of captured rights.
    The producer of the request must have held all of them. -/
structure Result (p : Schema.Program) (parent : HostSpawn.Snapshot) (a : HostSpawn.Request)
    (dst : Nat) (xs : List Slot) (b : Raw.Budget) (m child worker : Node obs) : Prop where
  source : a.entry = loaded xs ∧ a.copies = xs.filterMap handle ∧
    ∀ h ∈ xs.filterMap handle, h ∈ parent.grants.cells
  ids : ((xs.filterMap handle).map (·.id)).Nodup
  moved : ∃ args x y, child.ctrl = ⟨caller a.tag dst args x y 0,[],0⟩ ∧
    worker.ctrl.saved = [caller a.tag dst args x y 1] ∧
    relay a.entry args = some (a.entry,remaining xs) ∧
    dispose a.entry (plan (xs.map Slot.ty)) = some (remaining xs)
  cursor : Raw.beginAt Raw.machine p a.tag = some child.ctrl ∧
    Raw.step Raw.machine p b {} child.ctrl = ⟨.call,.running,worker.ctrl⟩
  stored : child.data.host.calls.live = ⟨a.tag,ordinary xs xs.length,[],[],none⟩ ∧
    worker.data.host.calls.saved = [child.data.host.calls.live] ∧
    worker.data.host.calls.room = b.depth-2
  stable : worker.data.host.calls.input = m.data.host.calls.input ∧
    worker.data.host.world = m.data.host.world ∧ worker.data.host.tape = m.data.host.tape ∧
    worker.data.next = m.data.next ∧ worker.data.stock = m.data.stock
  held : child.aux = holds xs ∧ worker.aux = holds xs
  free : Separate child ∧ Separate worker
  typed : Calls.shape p child.data.host.calls = true ∧ Calls.shape p worker.data.host.calls = true
  active : ∃ g, p.fns[dst]? = some g ∧
    worker.data.host.calls.live = ⟨dst,ordinary xs g.locals.length,[],[],none⟩ ∧
    FixedSlots.Active p g (table xs) worker.ctrl.live.stack ∧
    Static.Admissible p (erase p g) (projected xs)

variable {p : Schema.Program} {a : HostSpawn.Request} {src dst n : Nat} {b : Raw.Budget}
    {xs : List Slot} {parent : HostSpawn.Snapshot} {f g : Func} {ops : List Schema.Operand}

theorem control {body : Raw.Block} {args : List Arg} {x y : Span}
    (start : p.fns[src]? = some f) (dest : p.fns[dst]? = some g)
    (entry : f.body = some (code dst args x y)) (service : g.body = some body)
    (space : 0 < b.steps ∧ 1 < b.depth) :
    Raw.beginAt Raw.machine p src = some ⟨caller src dst args x y 0,[],0⟩ ∧
      Raw.step Raw.machine p b {} ⟨caller src dst args x y 0,[],0⟩ =
        ⟨.call,.running,⟨Raw.start Raw.machine dst body,[caller src dst args x y 1],1⟩⟩ := by
  constructor
  · simp [Raw.beginAt,start,entry]
    rfl
  have next : Raw.plan p {} ⟨.Call none (.Fn dst) args [],0,x⟩ = .call dst false false body := by
    simp [Raw.plan,Raw.invoke,dest,service]
  have first : Raw.machine.fetch ⟨code dst args x y,0⟩ =
      some (⟨.Call none (.Fn dst) args [],0,x⟩,⟨code dst args x y,1⟩) := rfl
  simp only [Raw.step,caller,Raw.dispatch,first,Raw.fetch,Raw.locking,Bool.false_and,
    Bool.false_eq_true,ite_false,show ¬ 0 + 1 > b.steps by omega,next,Raw.act,
    List.length_nil,show ¬ 0 + 1 ≥ b.depth by omega]

theorem advance (issued : HostSpawn.Decoded.Prepared f parent n src ops a)
    (ok : admissible p a ops.length dst xs b = true) (m : Node obs) :
    ∃ child worker, run p a ops.length dst xs b m = some (child,worker) ∧
      Result p parent a dst xs b m child worker := by
  have pass := ok
  simp only [admissible,checked,Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true] at pass
  obtain ⟨⟨⟨⟨⟨valid,ids⟩,recv⟩,pair⟩,g,atG,layout⟩,space⟩ := pass
  have sent := captured issued recv
  obtain ⟨h,k,args,x,y,atH,atK,_,link,entry,_,moved,clean⟩ := verified xs pair
  cases Option.some.inj (atK.symm.trans atG)
  obtain ⟨body,service,active⟩ := FixedSlots.setup layout (supported link) dst
  obtain ⟨first,next⟩ := control atH atK entry service space
  have details := link
  simp only [Closure.contract,Bool.and_eq_true,decide_eq_true_eq,List.length_map] at details
  obtain ⟨⟨⟨⟨⟨left,right⟩,width⟩,_⟩,_⟩,_⟩ := details
  obtain ⟨_,fit,_⟩ := resident valid left p
  rw [width] at fit
  obtain ⟨_,typed,admitted⟩ := resident valid right p
  let child := initial m b a.tag xs ⟨caller a.tag dst args x y 0,[],0⟩
  let worker := forward child dst g.locals.length xs
    ⟨Raw.start Raw.machine dst body,[caller a.tag dst args x y 1],1⟩
  refine ⟨child,worker,?_,⟨sent,ids,⟨args,x,y,rfl,rfl,?_,?_⟩,⟨first,next⟩,⟨rfl,rfl,?_⟩,
    ⟨rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl⟩,?_,?_,⟨g,atK,rfl,active,admitted⟩⟩⟩
  · simp [run,ok,atK,first,next,guard,child,worker]
  · rw [sent.1]; exact moved
  · rw [sent.1]; exact clean
  · change b.depth-1-1 = b.depth-2
    omega
  · constructor <;> intro i here <;> simp only [child,worker,initial,forward,holds,Option.isSome_map]
      at here <;> exact vacant here
  · simp [Calls.shape,Calls.State.acts,child,worker,initial,forward,atH,atK,fit,typed]

/-- Every handle in the worker came from the parent. The old frame
    cannot move or drop the same capture a second time. -/
theorem authorized {m child worker : Node obs}
    (done : Result p parent a dst xs b m child worker) {i : Nat} {v : S1.Value}
    (live : worker.aux i = some v) :
    ∃ h ∈ parent.grants.cells, v = wrapped h ∧ remaining xs i = none ∧
      S1.operand (remaining xs) (.move i) = none ∧ dropPlace (remaining xs) ⟨i,[]⟩ = none := by
  rw [done.held.2,holds,table] at live
  cases hit : xs[i]? with
  | none => simp [hit] at live
  | some x =>
    cases x with
    | signed _ | unsigned _ => simp [hit,handle] at live
    | cell h t =>
      have own := done.source.2.2 h (List.mem_filterMap.mpr
        ⟨_,List.mem_of_getElem? hit,rfl⟩)
      simp only [hit,Option.bind_some,handle,Option.map_some,Option.some.injEq] at live
      exact ⟨h,own,live.symm,(linear hit).2⟩

def dispatch (p : Schema.Program) (f : Func) (n : Nat) (vers : List Nat)
    (σ : Sym) (parent : HostSpawn.Snapshot) (d src : Nat) (ops : List Schema.Operand)
    (dst : Nat) (xs : List Slot) (b : Raw.Budget) (m : Node obs) : Option (Node obs × Node obs) :=
  (HostSpawn.Decoded.check p f n vers σ parent (.Spawn d src ops)).bind
    fun (a,_) => run p a ops.length dst xs b m

theorem fromCheck {d : Nat} {σ : Sym} {vers : List Nat} {m child worker : Node obs}
    (ok : dispatch p f n vers σ parent d src ops dst xs b m = some (child,worker)) :
    ∃ a out, HostSpawn.Decoded.check p f n vers σ parent (.Spawn d src ops) = some (a,out) ∧
      Result p parent a dst xs b m child worker := by
  obtain ⟨⟨a,out⟩,asked,ran⟩ := Option.bind_eq_some_iff.mp ok
  have ready := (HostSpawn.Decoded.selected (V := Unit) (F := Unit) asked).2.1
  change run p a ops.length dst xs b m = some (child,worker) at ran
  have good : admissible p a ops.length dst xs b = true := by
    cases h : admissible p a ops.length dst xs b <;> try rfl
    rw [run,h] at ran
    contradiction
  obtain ⟨c,q,found,cert⟩ := advance ready good m
  cases Option.some.inj (found.symm.trans ran)
  exact ⟨a,out,asked,cert⟩

#print axioms authorized
#print axioms fromCheck
#print axioms control
#print axioms advance
end Makoto.S1.HostLive.StaticFlow.CellStep.Relay
