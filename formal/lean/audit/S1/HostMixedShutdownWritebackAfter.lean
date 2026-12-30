import HostMixedShutdownWritebackComplete

/-! Continue from the real receipt at site 36. The two endpoints
    are the recording lock and the next frame range check. Each
    carries the current host tape and a paid search continuation. -/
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
open Raw.EchoBudget.Guards (Watch Bound Caller sampled)
open Raw (erase machine)
variable {view next first : Watch}
    {initial : Config} {before : Mem} {credit : Raw.EchoBudget.Tokens}
open EchoReceive (put putOther)
open EchoWriteback (Entry Counted Slots atSlot)
open Nested.After (fetched)
variable {shift : Func} {start leave : Span}
variable {tick : Nat} {bs : List UInt8}

def Follow (p : Schema.Program) (shift : Func) (b : Raw.Budget)
    (saved : EchoStart.Saved) (body : EchoStart.Body) (inner : EchoHandoff.Inner)
    (h : Calls.State) (conn : Int) (s mid out : Store) (xs : List Int)
    (tick n k sent acc : Nat) (view : Watch) (d : Config) : Prop :=
  (sent < k ∧ d = lockAt saved body (tick+8) ∧ out = mid ∧ Credit p b d view.pop) ∨
  (sent = k ∧ ∃ ys final stop, EchoBuffer.Shift p h.input xs n k ys ∧
    EchoWriteback.Moved p shift h.live h.input mid xs ys n k ∧
    EchoWriteback.Done s final ys n k acc ∧ EchoFrameCall.Start final conn ys (n-k) (acc+k) ∧
    n-k < n ∧ tick+11 < stop ∧ stop ≤ b.steps ∧
    d = Slide.resume saved body inner stop (n-k) ∧ out = EchoFrameCall.headState final (n-k) ∧
    Credit p b d (Slide.sampleAfter view (n-k)))

theorem Receipt.writeback [Meaning]
    (receipt : Receipt p sender h conn xs n k acc t w z sent record)
    (same : ∀ q, Raw.Represents bs q ↔ q = p) (verified : EchoShiftInput.verified bs = true)
    (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (write : EchoWriteback.Site p g shift start leave)
    (who : EchoReceive.Caller p g h) (room : 0 < h.room)
    (buf : EchoBuffer.Ready xs n) (positive : 0 < k)
    (ok : check p = true) (types : writeTypes p = true)
    (localOK : Scan.types p = true) (slide : Slide.check p = true)
    (flow : Raw.EchoBudget.Guards.ShiftLoop.valid p = true)
    (ready : alignedService p g b (cursor saved body inner j) (data h t w) = true)
    (paid : Credit p b (returned saved body inner tick) view)
    (prior : view.here.head? = some (.seen (.drain n))) :
    let s := EchoFrameCall.restored t record sent
    ∃ d mid out, EchoWriteback.Counted s mid xs n k sent acc ∧
      Passage p g b (returned saved body inner tick) (data h s z) d (data h out z) ∧
      alignedService p g b d (data h out z) = true ∧
      Follow p shift b saved body inner h conn s mid out xs tick n k sent acc view d := by
  obtain ⟨d,mid,counted,path,aligned,step⟩ := receipt.dispatch point write who ok types ready paid
  rcases step with ⟨short,eq,credit⟩|⟨rfl,eq,credit⟩
  · exact ⟨d,mid,mid,counted,path,aligned,.inl ⟨short,eq,rfl,credit⟩⟩
  subst d
  obtain ⟨ys,out,stop,shifted,move,done,start,smaller,after,bound,rest,shape,left⟩ :=
    Slide.complete (EchoTyped.shifts same verified) slide flow types localOK
      (Nested.After.source point write) write who room buf receipt.next counted receipt.socket
      positive aligned credit prior
  exact ⟨_,mid,_,counted,path.chain rest,shape,
    .inr ⟨rfl,ys,out,stop,shifted,move,done,start,smaller,after,bound,rfl,rfl,left⟩⟩

#print axioms Receipt.writeback
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send
