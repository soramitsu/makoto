import HostMixedShutdownSenderDrive

/-! Recover the suspended service and its shape from the actual
    caller at site 35. Its third argument is the measured extent.
    Only slot 26 is cleared for the mutable report loan. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open WorkerTurn (Mem Config)
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {g sender : Func} {worker b : Raw.Budget}
    {c d e : Config} {m u v : Mem} {a : Raw.Advice} {x : Nested.Stack}
open Worker (IOState)
variable {body : EchoStart.Body} {inner : EchoHandoff.Inner} {saved : EchoStart.Saved}
    {j k n sent acc : Nat} {conn : Int} {xs : List Int}
    {h : Calls.State} {s t : Store} {w z : IOState emptyObs}
    {record : Raw.Full.Value} {code : Raw.Block}
    {frame : Func} {sp : Span} {sites : EchoFrameCall.Spans}

def cursor (saved : EchoStart.Saved) (body : EchoStart.Body)
    (inner : EchoHandoff.Inner) (j : Nat) : Config :=
  EchoStart.cursor saved j (Scan.waiting body inner 8)

def data (h : Calls.State) (t : Store) (w : IOState emptyObs) : Mem :=
  ⟨HostLive.Machine.put h t,w.world,w.tape⟩

def context (saved : EchoStart.Saved) (body : EchoStart.Body) (inner : EchoHandoff.Inner)
    (j : Nat) (h : Calls.State) (t : Store) : Nested.Stack :=
  ⟨Complete.pending body inner 9,saved,{h.live with store := EchoReceive.put t 26 Raw.Full.empty},
    h.saved,[(3,some ⟨26,[]⟩)],some 27,h.room-1,j+1⟩

def entered (x : Nested.Stack) (code : Raw.Block) : Config :=
  ⟨Raw.start Raw.machine 5 code,x.caller::x.below,x.offset⟩

def sending (h : Calls.State) (sender : Func) (t : Store) (conn : Int)
    (xs : List Int) (k : Nat) (w : IOState emptyObs) : Mem :=
  ⟨EchoFrameCall.toSend h t sender conn xs k,w.world,w.tape⟩

theorem cleared (shape : typed p g t = true) :
    typed p g (EchoReceive.put t 26 Raw.Full.empty) = true := by
  simp only [typed,Bool.and_eq_true,beq_iff_eq,Raw.Full.Static.zipAll] at shape ⊢
  refine ⟨by simpa [EchoReceive.put] using shape.1,fun i value d slot decl => ?_⟩
  by_cases eq : 26 = i
  · subst i
    have lt := (List.getElem?_eq_some_iff.mp decl).choose
    rw [← shape.1] at lt
    simp [EchoReceive.put,lt] at slot
    subst value
    rfl
  exact shape.2 i value d (by simpa [EchoReceive.put,eq] using slot) decl

theorem safe (room : 0 < h.room)
    (ready : alignedService p g worker (cursor saved body inner j) (data h t w) = true) :
    Safe p g worker (context saved body inner j h t) := by
  intro c m actor free id shape
  simp only [alignedService,aligned,cursor,EchoStart.cursor,data,HostLive.Machine.put,
    eng,HostLive.Machine.engine,Calls.State.depth,Calls.shape,Calls.State.acts,List.all_cons,
    Bool.and_eq_true,beq_iff_eq] at ready
  obtain ⟨⟨⟨⟨⟨who,below⟩,deep⟩,_⟩,clear⟩,typed,prior⟩ := ready
  have depth : h.room-1 + (h.saved.length+1)+1 = worker.depth := by omega
  simp only [Calls.shape,Calls.State.acts,List.all_cons,Bool.and_eq_true] at shape
  simp only [alignedService,aligned,Nested.embed,Parser.Offset.embed,context,Nested.memory,
    Complete.pending,eng,HostLive.Machine.engine,Calls.State.depth,Calls.shape,Calls.State.acts,
    List.length_cons,List.all_cons,List.map_cons,below,who,actor,free,id,clear,depth,prior]
  simp [← id,shape.1]
  split at typed <;> try contradiction
  exact cleared typed

#print axioms cleared
#print axioms safe
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send
