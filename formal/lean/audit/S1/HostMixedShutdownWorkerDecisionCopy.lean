import HostMixedShutdownWorkerScannerCertified

/-! Read the parser result out of the actual resumed worker. The
    duplicated length and first decision have the checked local
    types even at zero and the overflow sentinel. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open WorkerTurn (Mem Config)
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

namespace Walk
variable {p : Schema.Program} {f g : Func} {decl : Out}
    {x y : Int} {b : Raw.Budget} {loc : Nat → Span}
    {z q w : Start} {body : EchoStart.Body} {sp : Span}
    {counter : EchoCounter.Site → Stmt} {t : Store}
    {frame sender : Func} {sites : EchoFrameCall.Spans} {inner : EchoHandoff.Inner}
    {c d e : Config} {m u v : Mem} {n r : Nat}


namespace Scan
open EchoFrameCall (headState awaitFrame checkOp frameOp)
open EchoStart (cursor)
variable {code : Raw.Block}

variable {bs : List UInt8}

namespace Decision
open EchoFrameCall (Clear small long)
open EchoReceive (put putOther)

def locals (p : Schema.Program) : Bool :=
  p.fns[7]?.any fun g => EchoReceive.localType g 23 (.Int .Usize) &&
    EchoReceive.localType g 24 .Bool && EchoReceive.localType g 25 .Bool

def lengthAt (w : Start) (x : Int) (t : Store) :=
  put (workerStore w x t) 23 (number (parsedSize w x) .Usize)
def first (w : Start) (x : Int) (t : Store) :=
  put (lengthAt w x t) 24 (bit (decide (parsedSize w x = 0)))

structure Copied (p : Schema.Program) (g : Func) (w : Start) (x : Int) (t : Store) : Prop where
  copy : Machine.perform p (after w x (workerStore w x t)) (.Let 23 (.Use (.Copy 22))) =
    .ok {data := after w x (lengthAt w x t)}
  valid : typed p g (lengthAt w x t) = true
  compare : Machine.perform p (after w x (lengthAt w x t)) (.Let 24 small) =
    .ok {data := after w x (first w x t)}
  short : typed p g (first w x t) = true
  clear : Clear (first w x t)
  len : (first w x t).locals[23]? = some (number (parsedSize w x) .Usize)
  flag : (first w x t).locals[24]? = some (bit (decide (parsedSize w x = 0)))

theorem copied (h : Layout p g body sp b x y w)
    (check : locals p = true) (read : Read w x y t)
    (ok : typed p g (workerStore w x t) = true) : Copied p g w x t := by
  have input : EchoFrameCall.Start t x
      (EchoHandoff.received x (EchoStart.bytes 4096) 0 (reply w x)) (used w x) 0 := by
    simpa only [Nat.zero_add,used] using read.start
  have clean := input.lent.1
  have ret : Clear (workerStore w x t) := clean.write _ (EchoReceive.numberFree ..)
  have slot : (workerStore w x t).locals[22]? = some (number (parsedSize w x) .Usize) :=
    clean.atSlot (by decide) _
  have raw : compute (workerStore w x t) (.Use (.Copy 22)) =
      .ok (number (parsedSize w x) .Usize,workerStore w x t) := by
    rw [compute,EchoReceive.copy slot (EchoReceive.numberLive ..) (EchoReceive.numberFree ..)]
    rfl
  have next : Clear (lengthAt w x t) := ret.write _ (EchoReceive.numberFree ..)
  have atLen : (lengthAt w x t).locals[23]? = some (number (parsedSize w x) .Usize) :=
    ret.atSlot (by decide) _
  have range : Raw.Data.inRange .Usize (parsedSize w x) = true := by
    apply (Raw.Full.rangeEq ..).mpr
    change 0 ≤ (parsedSize w x : Int) ∧ (parsedSize w x : Int) < 2^64
    unfold parsedSize EchoFrameInput.expected
    split <;> try split
    all_goals omega
  simp only [locals,h.who.fn,Option.any_some,Bool.and_eq_true] at check
  have fits : typed p g (lengthAt w x t) = true :=
    localWrite ok check.1.1 (Static.hasFits (by rfl) (.number range))
  have zeroConst (s : Store) : readOperand s (.Const (.Int "0" .Usize)) =
      some (number (0 : Nat) .Usize,s) := by cbv
  exact ⟨ret.localStep h.who (by decide) raw (EchoReceive.numberLive ..),fits,
    EchoFrameCall.equalStep h.who next (by decide) atLen (zeroConst _),
    localWrite fits check.1.2 (Static.hasFits (by rfl) .bit),
    next.write _ (EchoReceive.bitFree ..),
    (putOther (by decide : 24 ≠ 23)).trans atLen,next.atSlot (by decide) _⟩

#print axioms copied
end Decision
end Scan
end Walk
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
