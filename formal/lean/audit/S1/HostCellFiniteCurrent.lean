import HostCellOrdinary
import EchoParentCheck

/-! The finite trial keeps the released parent and its actual clock.
    Parsing the supplied decimal limit consumes more than the earlier
    64-tick budget. Account for it before constructing either cell. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

def budget : Raw.Budget := ⟨128,3⟩

structure Current (p : Schema.Program) (f : Func) (q : Start) : Prop where
  fn : p.fns[10]? = some f
  frame : q.aux = fixed
  separate : Separate q
  tick : q.ctrl.ticks = 86
  history : q.data.host.world.history = [.env,.env,.net]
  active : q.ctrl.live.fid = 10
  site : ∃ win tail loc next, q.ctrl.live.stack = .block win :: tail ∧
    Raw.machine.fetch win = some (⟨EchoParent.currentOp,28,loc⟩,next)
  call : q.data.host.calls.live.fid = 10
  config : EchoParent.Before (store q) 1 1
  views : q.data.host.calls.live.views = []
  bottom : q.data.host.calls.saved = []
  saved : q.ctrl.saved = []
  fresh : q.ctrl.live.waited = false
  clear : q.ctrl.live.unlock = false
  cursor : q.data.next = 2
  free : available (store q) 20 = true
  task : EchoParent.current p = true
  parent : p.entry = some 10

def atCurrent (q : Start) : Bool :=
  match q.ctrl.live.stack with
  | .block w :: _ =>
    match Raw.machine.fetch w with
    | some (⟨.Call (some 20) (.Fn 35) [] [],28,_⟩,_) => true
    | _ => false
  | _ => false

def localState (s : Store) : Bool :=
  decide (47 < s.locals.length) && s.locals.all (fun v => v.owners.isEmpty) && s.tickets.isEmpty &&
    s.locals[3]? == some (number 1 .U64) && s.locals[5]? == some (number 1 .I64) &&
    available s 26 && available s 20

def observe (q : Start) : Bool :=
  q.ctrl.ticks == 86 && q.data.host.world.history == [.env,.env,.net] &&
  q.ctrl.live.fid == 10 && atCurrent q && q.data.host.calls.live.fid == 10 &&
  localState (store q) && q.data.host.calls.live.views.isEmpty &&
  q.data.host.calls.saved.isEmpty && q.ctrl.saved.isEmpty &&
  !q.ctrl.live.waited && !q.ctrl.live.unlock && q.data.next == 2

theorem observed {p : Schema.Program} {f : Func} {q : Start}
    (fn : p.fns[10]? = some f) (frame : q.aux = fixed) (sep : Separate q)
    (task : EchoParent.current p = true) (entry : p.entry = some 10)
    (ok : observe q = true) : Current p f q := by
  simp only [observe,Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff,Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨tick,history⟩,active⟩,site⟩,call⟩,state⟩,views⟩,bottom⟩,saved⟩,
    fresh⟩,clear⟩,cursor⟩ := ok
  simp only [localState,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.isEmpty_iff,
    List.all_eq_true] at state
  obtain ⟨⟨⟨⟨⟨⟨size,owner⟩,tickets⟩,cap⟩,listener⟩,free⟩,id⟩ := state
  refine ⟨fn,frame,sep,tick,history,active,?_,call,?_,views,bottom,saved,fresh,clear,cursor,
    id,task,entry⟩
  · unfold atCurrent at site
    split at site <;> try contradiction
    rename_i w tail top
    split at site <;> try contradiction
    exact ⟨w,tail,_,_,top,by assumption⟩
  · exact ⟨⟨⟨by omega,fun i v slot => owner v (List.mem_of_getElem? slot)⟩,by omega,tickets⟩,
      by decide,by decide,cap,listener,free⟩

#print axioms observed
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite
