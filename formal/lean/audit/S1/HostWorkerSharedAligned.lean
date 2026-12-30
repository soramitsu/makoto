import HostWorkerSharedComplete
import HostWorkerSignalTask

/-! Check the continuous scheduler on the service continuation, using the
    typed worker store at the atomic cut and the saved caller from dispatch. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
open Schema Raw.Full Raw.Full.Goal EchoParent
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open WorkerTurn (Mem Config)
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {decl : Out}
    {x y old : Int} {b : Raw.Budget} {loc : Nat → Span}
    {z q w : Start} {body : EchoStart.Body} {sp : Span}
    {counter : EchoCounter.Site → Stmt} {t : Store}

def service (w : Start) (x : Int) (t s : Store) : Mem :=
  {(closed w x t) with calls := HostLive.Machine.put w.data.host.calls s}

def alignedService (p : Schema.Program) (g : Func) (b : Raw.Budget) (c : Config)
    (m : Mem) := aligned b c m && eng.shape p g m

theorem serviceShape [Meaning] (call : Transfer p f g decl body b duo x y z q w)
    (sites : EchoClose.Bundle p g loc body.code counter)
    (depth : 1 < b.depth) (s : Store) (fit : typed p g s = true)
    (n : Nat) (tail : Raw.Spine Raw.Window) :
    alignedService p g b (EchoStart.cursor w.ctrl.saved n tail) (service w x t s) = true := by
  obtain ⟨h,args,a,c,idx,_,_,frame,_⟩ := call.carried.controls
  have d := call.carried
  have ok := d.typed.2
  have room : b.depth-2+1+1 = b.depth := by omega
  simp only [Calls.shape,Calls.State.acts,d.service,d.suspended,d.caller,sites.worker,
    idx,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true] at ok
  simp only [alignedService,aligned,service,EchoStart.cursor,eng,HostLive.Machine.engine,
    Calls.shape,Calls.State.acts,HostLive.Machine.put,d.service,d.suspended,d.caller,
    sites.worker,idx,List.all_cons,List.all_nil,fit,ok.2,frame,Child.after,
    EchoClosure.caller,Calls.State.depth,d.space,List.length_cons,List.length_nil,room,beq_self_eq_true,Bool.and_true]
  <;> rfl

theorem restoredShape [Meaning] (call : Transfer p f g decl body b duo x y z q w)
    (depth : 1 < b.depth) (args : List Arg) (a c : Span) (n : Nat) :
    alignedService p g b ⟨EchoClosure.caller args a c 1,[],n⟩
      (restored w t b x y old) = true := by
  obtain ⟨h,_,_,_,idx,_⟩ := call.carried.controls
  have d := call.carried
  have ok := d.typed.2
  have room : b.depth-2+1+1 = b.depth := by omega
  simp only [Calls.shape,Calls.State.acts,d.suspended,d.caller,
    idx,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true] at ok
  simp only [alignedService,aligned,restored,up,eng,HostLive.Machine.engine,
    Calls.shape,Calls.State.acts,idx,List.all_cons,List.all_nil,EchoClosure.caller,
    Calls.State.depth,List.length_nil,Nat.add_zero,room,beq_self_eq_true,Bool.and_true]
  exact ok.2

#print axioms serviceShape
#print axioms restoredShape
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
