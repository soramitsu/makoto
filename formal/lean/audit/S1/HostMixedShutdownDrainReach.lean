import HostMixedShutdownDrainWide

/-! Induct on the current live extent, not on the number of host
    replies. Incomplete data returns to the lock without discarding
    the suffix. Only a complete frame may require another parse. -/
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

theorem onShort [Meaning] (src : Source p g b body inner)
    (who : EchoReceive.Caller p g calls) (room : 0 < base.data.host.calls.room)
    (lock : Lock p g b base x y body n)
    (smaller : ∀ v, v < u → At p g b base x y body inner n v)
    (held : Held x y got n s) (charged : Rounds.Charged w)
    (input : EchoFrameCall.Start s x xs u acc) (len : k = EchoBuffer.first xs u)
    (ready : alignedService p g b (parsed under body inner j)
      (data calls (EchoFrameCall.returned s u k) w) = true)
    (paid : Credit p b (parsed under body inner j) (watch n u)) :
    Eval p b base y (parsed under body inner j) (EchoFrameCall.returned s u k) w := by
  obtain ⟨edge,fit,left,flag⟩ := compare src who input len ready paid
  obtain ⟨_,branch⟩ := indexed (j := 28)
    (kind := .If (.Copy 24) (EchoFrameCall.shortArm src.locations) []) src.point
    (by decide : 4 < 9) rfl
  have typed := activeType who fit
  by_cases zero : k = 0
  · rw [decide_eq_true zero] at flag
    let arm := EchoFrameCall.shortArm src.locations
    obtain ⟨chosen,first⟩ := left.line (stack := .block ⟨arm,0⟩ :: waiting body inner 5)
      (next := watch n u) branch (by decide) fit (EchoFrameCall.branchStep who flag _) rfl
      ⟨rfl,rfl⟩ rfl
    obtain ⟨exit,rest⟩ := first.line (pc := 29) (sp := src.locations.short)
      (k := .Break 0) (stack := body.inside 16) (next := (watch n u).pop)
      rfl (by decide) (during (z := w) who fit typed)
      (EchoReceive.ordinary who rfl (show Raw.Full.perform g (short s u k) (.Break 0) =
        .ok {data := short s u k} from rfl)) rfl ⟨rfl,rfl⟩ rfl
    have keep := shortHeld (u := u) (k := k) held
    have current := shortInitial (k := k) input
    have size := input.bound
    exact back who (edge.chain (chosen.chain exit)) rfl
      (finish lock who keep charged current.toSlots current.previous (by omega) current.running
        (during who fit typed) rest
        (fun _ => ⟨_,_,keep.round current.toSlots input.ready current.array current.used⟩))
  rw [decide_eq_false zero] at flag
  obtain ⟨chosen,first⟩ := left.line (stack := .block ⟨[],0⟩ :: waiting body inner 5)
    (next := watch n u) branch (by decide) fit (EchoFrameCall.branchStep who flag _) rfl
    ⟨rfl,rfl⟩ rfl
  let d := EchoStart.cursor under (j+3) (waiting body inner 5)
  obtain ⟨pop,rest⟩ := first.expense (a := {}) (next := watch n u) (d := d)
    (u := data calls (short s u k) w) rfl (by change (0 : Nat) < 47;decide)
    (during (z := w) who fit typed) rfl ⟨rfl,rfl⟩ rfl
  exact back who (edge.chain (chosen.chain pop)) rfl
    (onWide src who room lock smaller held charged input len (Nat.pos_of_ne_zero zero)
      (during who fit typed) rest)

theorem allSizes [Meaning] (src : Source p g b body inner)
    (who : EchoReceive.Caller p g calls) (room : 0 < base.data.host.calls.room)
    (lock : Lock p g b base x y body n) (u : Nat) : At p g b base x y body inner n u := by
  induction u using Nat.strongRecOn with
  | ind u ih =>
    intro t io xs acc j got held input
    dsimp only
    intro ready paid charged
    obtain ⟨_,edge,fit,left⟩ := src.parser who room input ready paid
    exact back who edge rfl (onShort src who room lock ih held charged input rfl fit left)

theorem reach [Meaning] (src : Source p g b body inner)
    (who : EchoReceive.Caller p g calls) (room : 0 < base.data.host.calls.room)
    (lock : Lock p g b base x y body n) :
    Reach p g b base x y body inner n := by
  intro t io xs index acc j got held input
  exact allSizes src who room lock index (io := io) (j := j) held input

#print axioms onShort
#print axioms allSizes
#print axioms reach
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send.Drain
