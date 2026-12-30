import HostWorkerSharedTail

/-! A single return driver for the quiet and notifying arms.
    Keep the requested wake explicit. Its delivery to another
    thread belongs to the cooperative scheduler. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
open Schema Raw.Full Raw.Full.Goal EchoParent
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open WorkerTurn (perform runs matchesAdvice Mem Config)
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {decl : Out}
    {x y : Int} {b : Raw.Budget} {obs : Machine.Obs}
    {z q w : Start} {body : EchoStart.Body} {sp : Span}

variable {frame sender : Func} {sites : EchoFrameCall.Spans} {inner : EchoHandoff.Inner}

variable {loc : Nat → Span} {counter : EchoCounter.Site → Stmt} {t : Store}

variable {old : Int}

def notify (wake : Bool) := if wake then some 1 else (none : Option Nat)

def leave (p : Schema.Program) (b : Raw.Budget) (q : Start) :
    Option (Config × Option Nat × S1.Frame) := do
  guard (EchoClose.accepts p && q.ctrl.ticks == 20 && q.ctrl.live.fid == 7)
  let .block ⟨_,7⟩ :: [] := q.ctrl.live.stack | none
  let g ← p.fns[7]?
  let (m,wake) ← test p q
  let c ← EchoStart.run p b (plan wake) q.ctrl
  guard (!wake || (Signal.site c && Signal.recipient m && (p.fns[38]?).any EchoClose.unpark))
  let free ← WorkerTurn.release g q.aux
  let u ← EchoStart.run p b (suffix wake) c
  guard (u.live.fid == 14 && u.saved.isEmpty)
  let e := Raw.step Raw.machine p b {} u
  let .returned := e.status | none
  guard (WorkerTurn.finishData p m)
  return (e.state,notify wake,free)

theorem leaves [Meaning] (call : Transfer p f g decl body b duo x y z q w)
    (worker : EchoStart.Worker p g body sp)
    (sites : EchoClose.Bundle p g loc body.code counter) (live : EchoClose.Live t x y)
    (accepted : EchoClose.accepts p = true) (waiter : y = 0 ∨ y = 1)
    (range : Raw.Data.inRange .U64 old = true)
    (room : 27 + (decide (y ≠ 0)).toNat ≤ b.steps) :
    ∃ last : Raw.Frame Raw.Window, last.fid = 14 ∧
      leave p b (resumed w body x t old) =
        some (⟨last,[],27+(decide (y ≠ 0)).toNat⟩,notify (decide (y ≠ 0)),fun _ => none) := by
  let wake := decide (y ≠ 0)
  let k := resumed w body x t old
  have erased := WorkerTurn.cleared (q := k) sites call.carried.held.2
  obtain ⟨_,selected,read⟩ := tested call worker sites live range
  have first : EchoStart.run p b (plan wake) k.ctrl = some (atChoice w body loc wake) :=
    reaches sites w wake (by omega)
  obtain ⟨a,next,_,firstId,lastId,run,last⟩ := returns call sites wake room
  have ok : (!wake || (Signal.site (atChoice w body loc wake) &&
      Signal.recipient (returned w t x y old) && (p.fns[38]?).any EchoClose.unpark)) = true := by
    obtain ⟨h,idx,tag⟩ := sites.signal
    rcases waiter with rfl|rfl
    · rfl
    · simp only [recipient read,idx,Option.any_some,tag]
      rfl
  have done := finished call worker sites live old
  refine ⟨next,lastId,?_⟩
  have steps : k.ctrl.ticks = 20 := rfl
  have name : k.ctrl.live.fid = 7 := rfl
  have top : k.ctrl.live.stack = [.block ⟨body.code,7⟩] := rfl
  change test p k = some (_,wake) at selected
  change leave p b k = some (⟨next,[],27+wake.toNat⟩,notify wake,fun _ => none)
  simp only [leave,accepted,steps,name,top,beq_self_eq_true,Bool.and_self,guard,if_true,pure,
    Option.bind_eq_bind,Option.bind_some,sites.worker,selected,first,ok,erased,run,firstId,
    List.isEmpty_nil,last,done]

#print axioms leaves
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
