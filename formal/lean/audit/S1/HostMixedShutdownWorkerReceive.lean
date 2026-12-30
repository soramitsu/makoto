import HostMixedShutdownWorkerRound

/-! The receive and its two local copies keep the machine typed.
    The same effects also give the source-level trace, so the closing
    worker cannot be replaced by a different memory. -/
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

def sized (x y : Int) := EchoReceive.space (testedInput x y) 0
def raw (w : Start) (x y : Int) := HostLive.write (sized x y) 11 (some 4)
  (EchoReceive.output x (EchoStart.bytes 4096) 0 (reply w x))
def copy (w : Start) (x y : Int) := EchoReceive.put (raw w x y) 12 (number (reply w x).status .I64)
def flag (w : Start) (x y : Int) :=
  EchoReceive.put (copy w x y) 13 (bit (decide ((reply w x).status ≤ 0)))

structure Effects (p : Schema.Program) (g : Func) (sp : Span) (w : Start) (x y : Int) : Prop where
  first : Machine.perform p (host w (testedInput x y)) (.Let 10 EchoReceive.remaining) =
    .ok {data := host w (sized x y)}
  ask : Machine.perform p (host w (sized x y)) EchoReceive.kind = .ok {data := middle w x (raw w x y)}
  keep : Machine.perform p (middle w x (raw w x y)) (.Let 12 (.Use (.Copy 11))) =
    .ok {data := middle w x (copy w x y)}
  compare : Machine.perform p (middle w x (copy w x y)) (.Let 13 EchoReceive.stop) =
    .ok {data := middle w x (flag w x y)}
  guard : Machine.perform p (middle w x (flag w x y)) (.If (.Copy 13) [⟨.Break 0,15,sp⟩] []) =
    .ok {data := middle w x (flag w x y),advice := {condition := true}}
  exit : Machine.perform p (middle w x (flag w x y)) (.Break 0) =
    .ok {data := middle w x (flag w x y)}
  typedRaw : typed p g (raw w x y) = true
  typedCopy : typed p g (copy w x y) = true
  typedFlag : typed p g (flag w x y) = true

theorem Layout.effects (h : Layout p g body sp b x y w)
    (tested : statusTypes p = true) (no : (reply w x).status ≤ 0) :
    Effects p g sp w x y := by
  have input := h.ready
  have room := h.types.space
  obtain ⟨recv,done,_⟩ := EchoReceive.receive h.who input w.data.host.world w.data.host.tape
  have before : EchoReceive.Free (raw w x y) :=
    EchoReceive.freeAfter (input.toFree.put 10 (EchoReceive.numberFree ..)) done
  have afterCopy : EchoReceive.Free (copy w x y) := before.put 12 (EchoReceive.numberFree ..)
  have read : (raw w x y).locals[11]? = some (number (reply w x).status .I64) := done.status
  have copied : (copy w x y).locals[12]? = some (number (reply w x).status .I64) :=
    EchoReceive.putAt before (by decide) _
  have stop : (flag w x y).locals[13]? = some (bit true) :=
    (EchoReceive.putAt afterCopy (by decide : 13 ≤ 16) _).trans (by rw [decide_eq_true no])
  have decl := h.point.receive.types
  simp only [EchoReceive.declared,Bool.and_eq_true] at decl
  obtain ⟨⟨⟨⟨⟨⟨⟨_,buf⟩,_⟩,_⟩,_⟩,dst⟩,_⟩,_⟩ := decl
  simp only [statusTypes,h.point.receive.worker,Option.any_some,Bool.and_eq_true] at tested
  have written : typed p g (raw w x y) = true := by
    apply done.typed room
    · intro d slot
      simp only [resultSlot,slot,Bool.and_eq_true,decide_eq_true_eq] at dst
      exact dst.1.1.2
    intro j d eq slot
    cases eq
    simp only [EchoReceive.localType,slot,Option.any_some,Bool.and_eq_true,decide_eq_true_eq] at buf
    exact .inr (by rw [buf.2,show (EchoStart.bytes 4096).length = 4096 by exact List.length_replicate])
  have fitsCopy : typed p g (copy w x y) = true := localWrite written tested.1
    (Static.hasFits (by rfl) (Static.widen (done.statusHas p)))
  exact ⟨EchoReceive.ordinary h.who rfl (EchoReceive.makeSpace g input),recv,
    EchoReceive.ordinary h.who rfl (EchoReceive.copyStatus g before read),
    EchoReceive.ordinary h.who rfl (EchoReceive.test g afterCopy copied),
    EchoReceive.ordinary h.who rfl (EchoReceive.choose g stop [⟨.Break 0,15,sp⟩] []),
    EchoReceive.ordinary h.who rfl
      (show Raw.Full.perform g (flag w x y) (.Break 0) = .ok {data := flag w x y} from rfl),
    written,fitsCopy,localWrite fitsCopy tested.2 (Static.hasFits (by rfl) .bit)⟩

theorem Effects.trace (h : Effects p g sp w x y) :
    EchoReceive.Trace p (EchoReceive.path sp true)
      (host w (testedInput x y)) (after w x (flag w x y)) :=
  .step h.first (.step h.ask (.step h.keep (.step h.compare (.step h.guard (.step h.exit (.done _))))))

#print axioms Layout.effects
#print axioms Effects.trace
end Walk
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
