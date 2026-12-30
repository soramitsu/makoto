import HostWorkerSharedParser

/-! The decoded parser returns to the suspended worker or stops
    at a real clock limit. It consumes no further reply and never
    introduces a new handle. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
open Schema Raw.Full Raw.Full.Goal EchoParent
open HostReserve.VC.Package.Echo.Parent (emptyObs root)
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8192

open Positive (Suspended park pending)
variable {p : Schema.Program} {f g frame sender : Func} {decl : Out}
    {x y : Int} {z q w : Start} {t : Store} {body : EchoStart.Body}
    {inner : EchoHandoff.Inner} {code : Raw.Block} {bs : List UInt8} {s : Suspended}

structure Back (w : Start) (x : Int) (body : EchoStart.Body) (inner : EchoHandoff.Inner)
    (t : Store) (v : Start) : Prop where
  worker : v.ctrl.live = pending body inner
  closure : v.ctrl.saved = w.ctrl.saved
  ticks : 27 < v.ctrl.ticks ∧ v.ctrl.ticks ≤ 64
  host : v.data.host = Parser.back (callerAt w x body inner t) (workerStore w x t)
  handles : v.aux = Child.rights duo.mu duo.atom
  stock : v.data.stock = w.data.stock ∧ v.data.next = w.data.next
  answer : (store v).locals[22]? = some (number (parsedSize w x) .Usize)
  apart : Separate v

def Outcome (p : Schema.Program) (w : Start) (x : Int) (body : EchoStart.Body)
    (inner : EchoHandoff.Inner) (t : Store) (s : Suspended) : Prop :=
  (Parser.action p s = .fault .limit ∧ ∃ c m, Parser.execute p s = some (.limit c m) ∧
    Parser.Valid (callerAt w x body inner t) (workerStore w x t) (.limit c m)) ∨
  ∃ v, Parser.action p s = .next v ∧ Back w x body inner t v

theorem resumeParser (same : ∀ v, Raw.Represents bs v ↔ v = p)
    (ok : EchoFrameInput.verified bs = true) (localOK : Parser.check p = true)
    (d : Child.Dispatch p g body z root.budget duo x y q w)
    (read : Read w x y t) (entry : ParserEntry p root.budget w x y body frame inner code t s) :
    Outcome p w x body inner t s := by
  obtain ⟨result,done,valid⟩ := nested same ok localOK d read entry
  cases result with
  | limit c m => exact .inl ⟨by rw [Parser.action,done],c,m,done,valid⟩
  | returned c m =>
    obtain ⟨caller,below,lo,hi,rfl⟩ := valid
    have clear : EchoFrameCall.Clear (EchoFrameCall.awaitFrame t (used w x)) := by
      simpa only [Nat.zero_add,used] using read.start.lent.1
    refine .inr ⟨Parser.restore s c (Parser.back (callerAt w x body inner t) (workerStore w x t)),
      by simp [Parser.action,done],caller,below,⟨lo,hi⟩,rfl,entry.handles,
      entry.stock,clear.atSlot (by decide : 22 ≤ 32) _,?_⟩
    intro i found
    have old := entry.clear i found
    have ne : 22 ≠ i := by
      rintro rfl
      change (s.saved 22).isSome = true at found
      rw [entry.handles] at found
      contradiction
    exact (EchoReceive.putOther ne).trans old

#print axioms resumeParser
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
