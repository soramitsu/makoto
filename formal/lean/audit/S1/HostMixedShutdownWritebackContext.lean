import HostMixedShutdownWritebackDispatch
import HostMixedShutdownWritebackDrive

/-! Build the shift activation from the actual callee signature and
    the caller with the borrowed array replaced by holes. On return
    the caller is well typed with the computed byte array. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send.Slide
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open WorkerTurn (Mem Config)
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

open Worker (IOState)
open Raw.EchoBudget.Guards (Watch Bound Caller sampled)
open Raw (erase machine)
variable {p : Schema.Program} {g f shift : Func} {worker b : Raw.Budget}
    {x : Context} {c d e : Config} {m u v : Mem} {s t : Store} {a : Raw.Advice}
    {first view next : Watch} {initial : Config} {before : Mem} {answer : Calls.State}
variable {body : EchoStart.Body} {inner : EchoHandoff.Inner} {saved : EchoStart.Saved}
    {j k n acc : Nat} {xs ys : List Int} {h : Calls.State} {w : IOState emptyObs}
    {code : Raw.Block} {start leave : Span}
open EchoWriteback (Entry Slots atSlot)
open EchoReceive (put putOther)

def context (saved : EchoStart.Saved) (body : EchoStart.Body) (inner : EchoHandoff.Inner)
    (j : Nat) (h : Calls.State) (t : Store) (n : Nat) (w : IOState emptyObs) : Context :=
  ⟨Complete.pending body inner 16,saved,j+1,h,t,n,w⟩

def entered (x : Context) (code : Raw.Block) : Config :=
  ⟨Raw.start machine 6 code,x.caller::x.below,x.offset⟩

def localData (x : Context) (f : Func) (xs : List Int) (k n : Nat) :=
  active x (Goal.loaded f (EchoShiftInput.args xs k n))

def returned (saved : EchoStart.Saved) (body : EchoStart.Body) (inner : EchoHandoff.Inner)
    (j : Nat) := EchoStart.cursor saved j (Scan.waiting body inner 16)

theorem declarations (who : EchoReceive.Caller p g h) :
    EchoReceive.localType g 4 (.Array (.Int .U8) 4096) = true ∧
    EchoReceive.localType g 5 (.Int .Usize) = true := by
  have decl := who.types
  simp only [EchoReceive.declared,Bool.and_eq_true] at decl
  obtain ⟨⟨⟨⟨⟨⟨⟨_,buf⟩,used⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := decl
  exact ⟨buf,used⟩

theorem masked (who : EchoReceive.Caller p g h) (size : xs.length = 4096)
    (start : typed p g t = true) :
    typed p g (EchoWriteback.holes t xs.length) = true := by
  apply localWrite start (declarations who).1
  simp only [EchoWriteback.blank,fits,List.length_replicate,size,beq_self_eq_true,
    Bool.true_and,List.all_eq_true]
  intro v mem
  have eq := (List.mem_replicate.mp mem).2
  subst v
  rfl

theorem completed (who : EchoReceive.Caller p g h) (buf : EchoBuffer.Ready ys n)
    (start : typed p g t = true) :
    typed p g (EchoWriteback.finish t ys) = true := by
  apply localWrite (masked who buf.sized start) (declarations who).1
  simp only [EchoParse.input,fits,List.length_map,buf.sized,beq_self_eq_true,
    Bool.true_and,List.all_eq_true]
  intro v mem
  obtain ⟨y,atByte,rfl⟩ := List.mem_map.mp mem
  simp [number,fits,EchoParse.byte buf.bytes atByte]

theorem safe (room : 0 < h.room) (who : EchoReceive.Caller p g h)
    (target : EchoWriteback.Target p f) (size : xs.length = 4096)
    (ready : alignedService p g worker (shiftAt saved body inner j) (data h t w) = true) :
    Safe p g f worker (context saved body inner j h t xs.length w) := by
  intro c m actor free shape
  have borrow := masked who size (activeType who ready)
  simp only [alignedService,aligned,shiftAt,EchoStart.cursor,data,HostLive.Machine.put,
    eng,HostLive.Machine.engine,Calls.State.depth,Calls.shape,Calls.State.acts,List.all_cons,
    Bool.and_eq_true,beq_iff_eq] at ready
  obtain ⟨⟨⟨⟨⟨_,below⟩,deep⟩,_⟩,clear⟩,_,prior⟩ := ready
  have depth : h.room-1 + (h.saved.length+1)+1 = worker.depth := by omega
  simp only [alignedService,aligned,real,Scan.Nested.Lift.embed,context,active,stack,
    EchoWriteback.child,Complete.pending,eng,HostLive.Machine.engine,Calls.State.depth,
    Calls.shape,Calls.State.acts,List.length_cons,List.all_cons,List.map_cons,below,who.active,
    who.fn,target.found,actor,free,depth,prior,borrow,shape]
  simp [clear]

#print axioms declarations
#print axioms masked
#print axioms completed
#print axioms safe
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send.Slide
