import HostMixedShutdownDrainStep

/-! An exact send either empties the range or re-enters at a
    strictly smaller live byte count. The shift never changes
    the worker's world, tape, receive counter or close reservation. -/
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

theorem onShift [Meaning] (src : Source p g b body inner)
    (who : EchoReceive.Caller p g calls) (room : 0 < base.data.host.calls.room)
    (lock : Lock p g b base x y body n)
    (smaller : ∀ v, v < u → At p g b base x y body inner n v)
    (held : Held x y got n t) (charged : Rounds.Charged w)
    (buf : EchoBuffer.Ready xs u) (entry : Entry s xs u k k acc)
    (counted : EchoWriteback.Counted s t xs u k k acc)
    (positive : 0 < k)
    (ready : alignedService p g b (shiftAt under body inner j) (data calls t w) = true)
    (paid : Credit p b (shiftAt under body inner j) (watch n u)) :
    Eval p b base y (shiftAt under body inner j) t w := by
  have source := Nested.After.source src.point src.write
  obtain ⟨ys,tick,_,move,_,_,path,fit,credit⟩ := Slide.runShift
    (EchoTyped.shifts src.same src.shiftProof) src.shiftCheck src.shiftFlow source src.write
    who room buf entry counted ready paid
  obtain ⟨out,edits,done,writeback,typed,left⟩ :=
    Slide.decrementWithWrites source who src.write.access src.sendTypes entry counted fit credit
  have less : u-k < u := by have := entry.inside; omega
  obtain ⟨last,shape,rest⟩ := Slide.again source who src.types done.toSlots done.used typed left
    (n := u) rfl less
  have carried := held.edited edits
  have input : EchoFrameCall.Start out x ys (u-k) (acc+k) :=
    ⟨done.toSlots,carried.reserved.socket,done.array,done.used,done.counter,done.running,move.ready,done.checked⟩
  have route := path.chain (writeback.chain last)
  by_cases more : 0 < u-k
  · simp only [Slide.resume,Slide.sampleAfter,if_pos more] at route shape rest
    exact back who route rfl (smaller _ less carried input shape rest charged)
  simp only [Slide.resume,Slide.sampleAfter,if_neg more] at route shape rest
  have final := carried.write (i := 19) (by decide) (bit (decide (0 < u-k)))
  have count := done.checked
  refine back who route rfl (finish lock who final charged
    (done.toSlots.put 19 (EchoReceive.bitFree ..)) ((putOther (by decide : 19 ≠ 17)).trans done.counter)
    (by omega) ((putOther (by decide : 19 ≠ 18)).trans done.running) shape rest ?_)
  intro _
  exact ⟨_,_,final.round (done.toSlots.put 19 (EchoReceive.bitFree ..)) move.ready
    ((putOther (by decide : 19 ≠ 4)).trans done.array)
    ((putOther (by decide : 19 ≠ 5)).trans done.used)⟩

#print axioms onShift
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send.Drain
