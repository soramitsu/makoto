import HostTaskPositiveCall

/-! Between the ordinary Core segments, task_current reads the
    executing job's identity without consuming a heap draw or a host
    answer. The first loop header still carries its initial-entry flag. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Positive
open Schema Raw.Full Raw.Full.Goal Mutex.Accept
open Mutex (Start generic)
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b : Raw.Budget} {q v w u : Start}
    {xs : List Nat} {n : Nat} {x : Int}

structure Entry (p : Schema.Program) (depth : Nat) (q u : Start) : Prop where
  main : p.entry = some 10
  start : active q = true
  site : place Raw.machine q.ctrl.live.stack = 25
  finish : active u = true
  top : header u = true
  time : u.ctrl.ticks = q.ctrl.ticks+7
  kept : Kept q u
  cap : ∃ x : Int, (store q).locals[3]? = some (number x .U64) ∧ 0 < x ∧
    x < 2^64 ∧ (store u).locals[3]? = some (number x .U64)
  slots : (store u).locals[18]? = some (bit false) ∧
    (store u).locals[19]? = some (number 1 .U64) ∧
    (store u).locals[20]? = some (number 1 .U64) ∧
    (store u).locals[21]? = some (number 1 .U64) ∧
    (store u).locals[22]? = some (number 0 .U64)
  trace : ∃ f v w, p.fns[10]? = some f ∧
    runPathAt (clock depth q) p f [25,26] q = some v ∧
    Current p (clock depth q) v w ∧
    runPathAt (clock depth q) p f [29,0,30,31,32] w = some u

theorem checked (ok : setup p n q = some u) : Entry p n q u := by
  simp only [setup,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨_,⟨main,start⟩,f,found,x,lim,v,pre,w,call,_,post,_,⟨slots,time⟩,rfl⟩ := ok
  obtain ⟨before,kept⟩ := walked pre
  obtain ⟨after,last⟩ := walked post
  obtain ⟨cap,lo,hi⟩ := positive lim
  have now := called call
  simp only [installed,Bool.and_eq_true,beq_iff_eq] at slots
  obtain ⟨⟨⟨⟨⟨⟨⟨finish,top⟩,same⟩,a⟩,b⟩,c⟩,d⟩,e⟩ := slots
  refine ⟨main,start,?_,finish,top,time,(kept.trans now.kept).trans last,
    ⟨x,cap,lo,hi,same⟩,⟨a,b,c,d,e⟩,f,v,w,found,before,now,after⟩
  rw [runPathAt] at before
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Bool.and_eq_true,beq_iff_eq] at before
  obtain ⟨_,⟨⟨site,_⟩,_⟩,_⟩ := before
  exact site

theorem Entry.traced (h : Entry p n q u) (frame : q.aux = fixed) (o : Heap.Oracle) :
    ∃ f v w, p.fns[10]? = some f ∧
      RouteAt (clock n q) p f o [25,26] q v ∧ Current p (clock n q) v w ∧
      RouteAt (clock n q) p f o [29,0,30,31,32] w u ∧ Separate u := by
  obtain ⟨f,v,w,found,pre,call,post⟩ := h.trace
  have before := tracedAt frame (separate frame (vacantOf h.start)) pre o
  have rights := (call.kept.rights.trans before.result.2.2.1).trans frame
  have after := tracedAt rights (separate rights (vacantOf call.after)) post o
  exact ⟨f,v,w,found,before,call,after,after.result.2.1⟩

theorem inactive (other : q.ctrl.live.fid ≠ 10) : setup p n q = none := by
  cases eq : setup p n q with
  | none => rfl
  | some u =>
    have yes := (checked eq).start
    simp [active,other] at yes

theorem Entry.loop (h : Entry p n q u) :
    ∃ l w, u.ctrl.live.stack = [.loop l .top true,.block w] ∧
      l.site = 32 ∧ w.pc = 22 ∧ Constructor.current u = none := by
  have top := h.top
  unfold header at top
  split at top <;> try contradiction
  rename_i l w stack
  simp only [Bool.and_eq_true,beq_iff_eq] at top
  exact ⟨l,w,stack,top.1,top.2,by simp [Constructor.current,stack]⟩

#print axioms checked
#print axioms Entry.traced
#print axioms inactive
#print axioms Entry.loop

end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Positive
