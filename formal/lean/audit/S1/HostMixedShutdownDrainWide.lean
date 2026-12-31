import HostMixedShutdownDrainSend

/-! The overflow sentinel records a stop and breaks the loop.
    Every other nonzero size enters the checked sender branch. -/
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

theorem onWide [Meaning] (src : Source p g b body inner)
    (who : EchoReceive.Caller p g calls) (room : 0 < base.data.host.calls.room)
    (lock : Lock p g b base x y body n)
    (smaller : ∀ v, v < u → At p g b base x y body inner n v)
    (held : Held x y got n s) (charged : Rounds.Charged w)
    (input : EchoFrameCall.Start s x xs u acc) (len : k = EchoBuffer.first xs u)
    (pos : 0 < k)
    (ready : alignedService p g b (EchoStart.cursor under j (waiting body inner 5))
      (data calls (short s u k) w) = true)
    (paid : Credit p b (EchoStart.cursor under j (waiting body inner 5)) (watch n u)) :
    Eval p b base y (EchoStart.cursor under j (waiting body inner 5)) (short s u k) w := by
  obtain ⟨edge,fit,left,flag⟩ := limit src who input ready paid
  obtain ⟨_,branch⟩ := indexed (j := 31)
    (kind := .If (.Copy 25) (EchoFrameCall.longArm src.locations) []) src.point
    (by decide : 6 < 9) rfl
  have typed := activeType who fit
  by_cases overflow : k = EchoBuffer.overflow
  · rw [decide_eq_true overflow] at flag
    let arm := EchoFrameCall.longArm src.locations
    obtain ⟨chosen,first⟩ := left.line (stack := .block ⟨arm,0⟩ :: waiting body inner 7)
      (next := watch n u) branch (by decide) fit (EchoFrameCall.branchStep who flag _) rfl
      ⟨rfl,rfl⟩ rfl
    let out := put (wide s u k) 18 (bit true)
    have slots := wideSlots (k := k) input
    have yes (a : Store) : readOperand a (.Const (.Bool true)) = some (bit true,a) := by cbv
    obtain ⟨written,more⟩ := first.regular (pc := 32) (sp := src.locations.stop)
      (k := .Assign ⟨18,[]⟩ (.Const (.Bool true))) rfl (by decide)
      (during (z := w) who fit typed)
      (EchoWriteback.assignStep who slots (by decide) src.point.call.access.stop
        (yes _) (EchoReceive.bitLive _)) rfl
    have valid : Raw.Full.typed p g out = true :=
      localWrite typed src.point.stop (Static.hasFits (by rfl) .bit)
    obtain ⟨exit,rest⟩ := more.line (pc := 33) (sp := src.locations.exit)
      (k := .Break 0) (stack := body.inside 16) (next := (watch n u).pop)
      rfl (by decide) (during (z := w) who fit valid)
      (EchoReceive.ordinary who rfl (show Raw.Full.perform g out (.Break 0) =
        .ok {data := out} from rfl)) rfl ⟨rfl,rfl⟩ rfl
    have keep : Held x y got n out := (wideHeld held).write (by decide) _
    have count : out.locals[17]? = some (number acc .U64) :=
      (putOther (by decide : 18 ≠ 17)).trans ((putOther (by decide : 25 ≠ 17)).trans
        (shortInitial input).previous)
    have size := input.bound
    exact back who (edge.chain (chosen.chain (written.chain exit))) rfl
      (finish lock who keep charged (slots.put _ (EchoReceive.bitFree ..)) count
        (by omega) (atSlot slots (by decide) _) (during who fit valid) rest (by intro bad;contradiction))
  rw [decide_eq_false overflow] at flag
  obtain ⟨chosen,first⟩ := left.line (stack := .block ⟨[],0⟩ :: waiting body inner 7)
    (next := watch n u) branch (by decide) fit (EchoFrameCall.branchStep who flag _) rfl
    ⟨rfl,rfl⟩ rfl
  let d := EchoStart.cursor under (j+2) (waiting body inner 7)
  obtain ⟨pop,rest⟩ := first.expense (a := {}) (next := watch n u) (d := d)
    (u := data calls (wide s u k) w) rfl (by change (0 : Nat) < 47;decide)
    (during (z := w) who fit typed) rfl ⟨rfl,rfl⟩ rfl
  exact back who (edge.chain (chosen.chain pop)) rfl
    (send src who room lock smaller held charged input len pos overflow (during who fit typed) rest)

#print axioms onWide
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send.Drain
