import HostMixedShutdownDrainCopy
import HostMixedShutdownDrainReceipt

/-! Allocate a new progress record before every positive frame
    and send using the tape returned by the previous frame. -/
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
open Scan (waiting indexed)

theorem send [Meaning] (src : Source p g b body inner)
    (who : EchoReceive.Caller p g calls) (room : 0 < base.data.host.calls.room)
    (lock : Lock p g b base x y body n)
    (smaller : ∀ v, v < u → At p g b base x y body inner n v)
    (held : Held x y got n s) (charged : Rounds.Charged w)
    (input : EchoFrameCall.Start s x xs u acc) (len : k = EchoBuffer.first xs u)
    (pos : 0 < k) (normal : k ≠ EchoBuffer.overflow)
    (ready : alignedService p g b (EchoStart.cursor under j (waiting body inner 7))
      (data calls (wide s u k) w) = true)
    (paid : Credit p b (EchoStart.cursor under j (waiting body inner 7)) (watch n u)) :
    Eval p b base y (EchoStart.cursor under j (waiting body inner 7)) (wide s u k) w := by
  obtain ⟨_,record⟩ := indexed (j := 34) (kind := .Let 26 EchoFrameCall.record)
    src.point (by decide : 7 < 9) rfl
  have check := src.allocates
  simp only [Scan.Decision.acceptsRecord,who.fn,Option.any_some,Option.any_eq_true,
    Bool.and_eq_true] at check
  obtain ⟨_,_,type,fit⟩ := check
  have newRecord (t : Store) : compute t EchoFrameCall.record = .ok (EchoSend.fresh,t) := by cbv
  have live : typed p g (fresh s u k) = true := localWrite (activeType who ready) type fit
  obtain ⟨alloc,more⟩ := paid.regular record (by decide) ready
    (EchoFrameCall.Clear.localStep (wideSlots input) who (by decide) (newRecord _)
      EchoFrameCall.freshLive) rfl
  have entry : alignedService p g b (cursor under body inner (j+1))
      (data calls (fresh s u k) w) = true := during who ready live
  have inside : k ≤ u := by
    rcases input.ready.cases with ⟨zero,_⟩|⟨bad,_⟩|⟨_,bound,_⟩
    · exact False.elim (Nat.ne_of_gt pos (len.trans zero))
    · exact False.elim (normal (len.trans bad))
    rw [len]
    exact bound
  obtain ⟨z,sent,value,tick,receipt,_,_,path,left⟩ :=
    Send.complete src.same src.sendProof src.sendCheck src.sendFlow src.point who room input
      (choice input len pos normal) pos inside entry more
  have carried : Held x y got n (fresh s u k) := (wideHeld held).write (by decide) _
  exact back who (alloc.chain path) rfl
    (fromReceipt src who room lock smaller carried charged input.ready pos receipt entry left)

#print axioms send
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send.Drain
