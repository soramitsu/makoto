import HostMixedShutdownWorkerDecisionShort

/-! At the overflow sentinel the worker sets the stop flag.
    Otherwise the sender receives a fresh progress record. -/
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

open EchoParent

def second (w : Start) (x : Int) (t : Store) :=
  put (first w x t) 25 (bit (decide (parsedSize w x = EchoBuffer.overflow)))

def halt (w : Start) (x : Int) (t : Store) :=
  put (second w x t) 18 (bit true)

def progress (w : Start) (x : Int) (t : Store) :=
  put (second w x t) 26 EchoSend.fresh

def acceptsRecord (p : Schema.Program) :=
  p.fns[7]?.any fun g => g.locals[26]?.any fun d =>
    EchoReceive.localType g 26 d.ty && fits p true 64 d.ty EchoSend.fresh

structure Compared (p : Schema.Program) (g : Func) (w : Start) (x : Int) (t : Store) : Prop where
  test : Machine.perform p (after w x (first w x t)) (.Let 25 long) =
    .ok {data := after w x (second w x t)}
  typedTest : typed p g (second w x t) = true
  clear : Clear (second w x t)
  flag : (second w x t).locals[25]? = some (bit (decide (parsedSize w x = EchoBuffer.overflow)))
  stop : Machine.perform p (after w x (second w x t)) (.Assign ⟨18,[]⟩ (.Const (.Bool true))) =
    .ok {data := after w x (halt w x t)}
  typedStop : typed p g (halt w x t) = true
  record : Machine.perform p (after w x (second w x t)) (.Let 26 EchoFrameCall.record) =
    .ok {data := after w x (progress w x t)}
  typedRecord : typed p g (progress w x t) = true

theorem compared (h : Layout p g body sp b x y w)
    (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (check : locals p = true) (normal : acceptsRecord p = true)
    (out : Copied p g w x t) : Compared p g w x t := by
  have limit (s : Store) : readOperand s (.Const (.Int "18446744073709551615" .Usize)) =
      some (number EchoBuffer.overflow .Usize,s) := by
    have literal : "18446744073709551615".toInt? = some (EchoBuffer.overflow : Int) := by
      rw [show "18446744073709551615" = (EchoBuffer.overflow : Int).repr from rfl, Int.toInt?_repr]
    have size : Raw.Data.inRange .Usize 18446744073709551615 = true := by decide
    simp [readOperand,constant,literal,size,guard]
  have yes (s : Store) : readOperand s (.Const (.Bool true)) = some (bit true,s) := by cbv
  have fresh (s : Store) : compute s EchoFrameCall.record = .ok (EchoSend.fresh,s) := by cbv
  simp only [locals,h.who.fn,Option.any_some,Bool.and_eq_true] at check
  simp only [acceptsRecord,h.who.fn,Option.any_some,Option.any_eq_true,Bool.and_eq_true] at normal
  obtain ⟨_,_,type,fit⟩ := normal
  have clean : Clear (second w x t) := out.clear.write _ (EchoReceive.bitFree ..)
  have valid : typed p g (second w x t) = true :=
    localWrite out.short check.2 (Static.hasFits (by rfl) .bit)
  exact ⟨EchoFrameCall.equalStep h.who out.clear (by decide) out.len (limit _),
    valid,clean,out.clear.atSlot (by decide) _,
    EchoWriteback.assignStep h.who clean (by decide) point.call.access.stop (yes _) (EchoReceive.bitLive _),
    localWrite valid point.stop (Static.hasFits (by rfl) .bit),
    clean.localStep h.who (by decide) (fresh _) EchoFrameCall.freshLive,
    localWrite valid type fit⟩

#print axioms compared
end Decision
end Scan
end Walk
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
