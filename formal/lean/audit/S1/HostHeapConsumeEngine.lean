import HostHeapConsumeInputs

/-! Full.drive uses the original control stack. This engine remembers
    the callee's local layout and the caller's destination. Moving the
    whole input list leaves the parked caller with only vacant slots.
    The heap counters and the retirement ledger span both frames. -/
namespace Makoto.S1.HostReserve.Shared.Consume
open Schema Raw Full Raw.Full.SharedHeap
open Alias (blank)
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

structure Scope where
  child : Option (Func × Nat)
  mem : State

def home (s : State) : Scope := ⟨none,s⟩
def inner (j : Job) (s : State) : Scope := ⟨some (j.fn,j.caller.dst),s⟩

def layout (f : Func) (s : Scope) : Func :=
  match s.child with
  | some (g,_) => g
  | none => f

def installed (f : Func) (d : Nat) (s : State) (c : Option Cell) : State :=
  ⟨{s.data with store := blank f s.data.store.retired},[.pending d c]⟩

def push (p : Schema.Program) (f : Func) (a : Interface) (s : State) :
    StmtKind → Option Scope
  | .Call (some d) (.Fn i) args [] => do
    guard (forwarded f args && s.cells.isEmpty && s.data.store.retired.isEmpty &&
      typedAt f d (.Option (.Shared a.ty)))
    let g ← p.fns[i]?
    let t ← Calls.prepare p g (s.data.store.locals.take f.params.length)
    return ⟨some (g,d),⟨{s.data with store := t},[]⟩⟩
  | _ => none

def outside (a : Interface) (o : Heap.Oracle) (p : Schema.Program) (f : Func)
    (s : State) (k : StmtKind) : Except Full.Fault (Reply Scope Full.Value) :=
  match plan p {} ⟨k,0,⟨0,0,0⟩⟩ with
  | .call .. =>
    match push p f a s k with
    | some t => .ok {data := t}
    | none => .error .invalid
  | .enter _ =>
    match SharedHeap.choose f a s k,s.cells with
    | some (t,_),[.pending _ c] => .ok {data := home t,advice := {arm := if c.isSome then 0 else 1}}
    | _,_ => .error .invalid
  | _ => (Shared.perform a o p f s k).map fun v =>
      {data := home v.data,advice := v.advice,result := v.result}

def perform (a : Interface) (o : Heap.Oracle) (p : Schema.Program) (f : Func)
    (s : Scope) (k : StmtKind) : Except Full.Fault (Reply Scope Full.Value) :=
  match s.child with
  | none => outside a o p f s.mem k
  | some (g,d) => (Export.perform a o p g s.mem k).map fun v =>
    match v.result with
    | some c => {data := home (installed f d v.data c)}
    | none => {data := ⟨s.child,v.data⟩}

def engine (a : Interface) (o : Heap.Oracle) : Engine Scope Full.Value Full.Fault where
  perform := perform a o
  branch _ _ := .error .invalid
  shape p f s := Full.typed p (layout f s) s.mem.data.store
  finish p f s v := s.child.isNone && s.mem.cells.isEmpty && Full.finish p f s.mem.data.store v
  owned s := (Shared.engine a o).owned s.mem
  gone s := s.mem.data.store.retired
  held := Full.Value.owners
  invalid := .invalid
  limit := .limit
  stuck := .trapped

variable {p : Schema.Program} {a : Interface} {o : Heap.Oracle} {f : Func} {j : Job}
    {args : List Full.Value} {n fuel : Nat}
open Export (inputs)

theorem books (s : Scope) : (engine a o).books s = s.mem.books := Shared.books (a := a) (o := o) _

theorem pushed (sel : Checked p a f j) (ok : Static.Admissible p f args) :
    let s := home (initial (inputs f args) n fuel)
    let t := inner j (initial (inputs j.fn args) n fuel)
    perform a o p f s j.caller.send = .ok {data := t} ∧
      Full.valid (engine a o) p f s t ∧ Good t.mem := by
  have h := (producer sel).1
  have good := delegated sel ok
  have first := Export.ready (o := o) h good n fuel
  have balance : (inputs f args).inventory = (inputs j.fn args).inventory := by
    rw [Export.inventory,Export.inventory]
  have read : (inputs f args).locals.take f.params.length = args := by
    simp [inputs,← ok.count]
  refine ⟨?_,?_,first.good⟩
  · change outside a o p f (initial (inputs f args) n fuel) j.caller.send = _
    rw [outside,Caller.send,Calls.planCall rfl sel.slot sel.found]
    simp [push,guard,sel.moved,sel.opt,sel.slot,initial,BoxOracle.initial,read,
      Export.prepared h good,balance,show (inputs f args).retired = [] from rfl,inner]
  unfold Full.valid
  rw [books,books]
  refine ⟨first.left.shaped h good,?_,first.good.owners,List.nil_suffix⟩
  simp [home,inner,State.books,initial,BoxOracle.initial,balance]

#print axioms pushed
end Makoto.S1.HostReserve.Shared.Consume
