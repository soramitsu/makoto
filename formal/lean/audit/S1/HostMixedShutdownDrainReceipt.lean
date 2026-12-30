import HostMixedShutdownDrainExact

/-! Recover the charged world and tape from the verified receipt.
    A short write records the actual count and stops. A complete
    write moves the suffix through the verified shift. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send.Drain
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open WorkerTurn (Mem Config)
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

open Worker (IOState)
open Raw.EchoBudget.Guards (Watch)
open EchoReceive (put putOther)
open EchoWriteback (Entry Slots atSlot)
variable {p : Schema.Program} {g f frame sender shift : Func} {b : Raw.Budget}
    {body : EchoStart.Body} {inner : EchoHandoff.Inner} {saved : EchoStart.Saved}
    {j k n u sent acc tick : Nat} {x y got : Int} {xs ys : List Int}
    {h : Calls.State} {s t out : Store} {w z : IOState emptyObs}
    {record : Raw.Full.Value} {sp lo hi : Span} {sites : EchoFrameCall.Spans}
    {view : Watch} {d : Config} {bs : List UInt8}
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
variable {base : Mutex.Start}
local notation "calls" => base.data.host.calls
local notation "under" => base.ctrl.saved

theorem fromReceipt [Meaning] (src : Source p g b body inner)
    (who : EchoReceive.Caller p g calls) (room : 0 < base.data.host.calls.room)
    (lock : Lock p g b base x y body n)
    (smaller : ∀ v, v < u → At p g b base x y body inner n v)
    (held : Held x y got n t) (charged : Rounds.Charged w)
    (buf : EchoBuffer.Ready xs u) (positive : 0 < k)
    (receipt : Receipt p src.sender calls x xs u k acc t w z sent record)
    (ready : alignedService p g b (cursor under body inner j) (data calls t w) = true)
    (paid : Credit p b (returned under body inner tick) (watch n u)) :
    Eval p b base y (returned under body inner tick) (EchoFrameCall.restored t record sent) z := by
  have source := Nested.After.source src.point src.write
  have fit := receipt.alignedReturn (tick := tick) who src.point.call.access.sendFn
    src.sendCheck src.sendTypes ready
  obtain ⟨_,one,tally,edge,ok,left⟩ := countWithWrites source src.point who src.write.access
    src.sendTypes receipt.next fit paid
  obtain ⟨d,mid,two,counted,route,shape,step⟩ :=
    tally.routeWithWrites source src.point who src.write.access receipt.next ok left
  have valid := ((held.restored record sent).edited one).edited two
  have latest := src.charges receipt charged
  rcases step with ⟨short,rfl,credit⟩|⟨eq,rfl,credit⟩
  · have stopped := counted.stopped
    rw [decide_eq_true short] at stopped
    have := receipt.next.bound
    have := receipt.next.inside
    have := receipt.bound
    exact back who (edge.chain route) rfl
      (finish lock who valid latest counted.toSlots counted.total (by omega) stopped shape credit
        (by intro bad;contradiction))
  subst sent
  exact back who (edge.chain route) rfl
    (onShift src who room lock smaller valid latest buf receipt.next counted positive shape credit)

#print axioms fromReceipt
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send.Drain
