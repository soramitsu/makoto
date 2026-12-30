import HostMixedShutdownDrainPrepared

/-! Follow a returned parser at arbitrary depth and tick to the
    zero comparison, and from the later arm to the overflow test. -/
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
open EchoFrameCall (small long)

theorem compare (src : Source p g b body inner) (who : EchoReceive.Caller p g h)
    (input : EchoFrameCall.Start s x xs u acc) (len : k = EchoBuffer.first xs u)
    (ready : alignedService p g b (parsed saved body inner j)
      (data h (EchoFrameCall.returned s u k) w) = true)
    (paid : Credit p b (parsed saved body inner j) view) :
    let d := EchoStart.cursor saved (j+2) (waiting body inner 4)
    Passage p g b (parsed saved body inner j) (data h (EchoFrameCall.returned s u k) w)
      d (data h (short s u k) w) ∧
      alignedService p g b d (data h (short s u k) w) = true ∧ Credit p b d view ∧
      (short s u k).locals[24]? = some (bit (decide (k = 0))) := by
  obtain ⟨_,copy⟩ := indexed (j := 26) (kind := .Let 23 (.Use (.Copy 22))) src.point
    (by decide : 2 < 9) rfl
  obtain ⟨_,test⟩ := indexed (j := 27) (kind := .Let 24 small) src.point (by decide : 3 < 9) rfl
  have clean := input.lent.1
  have ret : Slots (EchoFrameCall.returned s u k) := clean.put _ (EchoReceive.numberFree ..)
  have slot : (EchoFrameCall.returned s u k).locals[22]? = some (number k .Usize) :=
    atSlot clean (by decide) _
  have raw : compute (EchoFrameCall.returned s u k) (.Use (.Copy 22)) =
      .ok (number k .Usize,EchoFrameCall.returned s u k) := by
    rw [compute,EchoReceive.copy slot (EchoReceive.numberLive ..) (EchoReceive.numberFree ..)]
    rfl
  have next : Slots (lengthAt s u k) := ret.put _ (EchoReceive.numberFree ..)
  have range : Raw.Data.inRange .Usize k = true := by
    apply (Raw.Full.rangeEq ..).mpr
    change 0 ≤ (k : Int) ∧ (k : Int) < 2^64
    rw [len]
    unfold EchoBuffer.first EchoFrameInput.expected
    split <;> try split
    all_goals omega
  have check := src.decisions
  simp only [Scan.Decision.locals,who.fn,Option.any_some,Bool.and_eq_true] at check
  have valid : typed p g (lengthAt s u k) = true :=
    localWrite (activeType who ready) check.1.1 (Static.hasFits (by rfl) (.number range))
  have typed : typed p g (short s u k) = true :=
    localWrite valid check.1.2 (Static.hasFits (by rfl) .bit)
  have zero (a : Store) : readOperand a (.Const (.Int "0" .Usize)) =
      some (number (0 : Nat) .Usize,a) := by cbv
  obtain ⟨edge,z⟩ := paid.regular copy (by decide) ready
    (EchoFrameCall.Clear.localStep ret who (by decide) raw (EchoReceive.numberLive ..)) rfl
  obtain ⟨go,left⟩ := z.regular test (by decide) (during (z := w) who ready valid)
    (EchoFrameCall.equalStep who next (by decide) (lengthSlot input) (zero _)) rfl
  exact ⟨edge.chain go,during who ready typed,left,atSlot next (by decide) _⟩

theorem limit (src : Source p g b body inner) (who : EchoReceive.Caller p g h)
    (input : EchoFrameCall.Start s x xs u acc)
    (ready : alignedService p g b (EchoStart.cursor saved j (waiting body inner 5))
      (data h (short s u k) w) = true)
    (paid : Credit p b (EchoStart.cursor saved j (waiting body inner 5)) view) :
    let d := EchoStart.cursor saved (j+1) (waiting body inner 6)
    Passage p g b (EchoStart.cursor saved j (waiting body inner 5)) (data h (short s u k) w)
      d (data h (wide s u k) w) ∧ alignedService p g b d (data h (wide s u k) w) = true ∧
      Credit p b d view ∧ (wide s u k).locals[25]? = some (bit (decide (k = EchoBuffer.overflow))) := by
  obtain ⟨_,test⟩ := indexed (j := 30) (kind := .Let 25 long) src.point (by decide : 5 < 9) rfl
  have top (a : Store) : readOperand a (.Const (.Int "18446744073709551615" .Usize)) =
      some (number EchoBuffer.overflow .Usize,a) := by
    have literal : "18446744073709551615".toInt? = some (EchoBuffer.overflow : Int) := by
      rw [show "18446744073709551615" = (EchoBuffer.overflow : Int).repr from rfl, Int.toInt?_repr]
    have size : Raw.Data.inRange .Usize 18446744073709551615 = true := by decide
    simp [readOperand,constant,literal,size,guard]
  have slot : (short s u k).locals[23]? = some (number k .Usize) :=
    (putOther (by decide : 24 ≠ 23)).trans (lengthSlot input)
  have check := src.decisions
  simp only [Scan.Decision.locals,who.fn,Option.any_some,Bool.and_eq_true] at check
  have typed : typed p g (wide s u k) = true :=
    localWrite (activeType who ready) check.2 (Static.hasFits (by rfl) .bit)
  have clear := (shortInitial (k := k) input).toSlots
  obtain ⟨go,left⟩ := paid.regular test (by decide) ready
    (EchoFrameCall.equalStep who clear (by decide) slot (top _)) rfl
  exact ⟨go,during who ready typed,left,atSlot clear (by decide) _⟩

#print axioms compare
#print axioms limit
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send.Drain
