import HostMixedCounterSlots

/-! The atomic refusal drops the mutex before the status return.
    The other arm preserves both shared handles and the tape position.
    No assumption on either oracle bit is needed to read the option. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter
open Offset.Alone
variable {p : Schema.Program} {obs : Machine.Obs} {g : Schema.Func}
    {req : HostBox.Request obs} {r : Sample obs} {x : Second obs}
    {q : Plan} {addr : Int} {cap : Nat} {y : Trial obs} {j : Constructor.Request}

    {w : Schema.Func} {b : Raw.Budget}

def readyAt (body : Raw.Block) (n : Nat) (u : Node obs) :=
  CellStep.installed u (OptionStep.frame body 17 (n+3)) .atomic (EchoShared.counter 2 3)

theorem switched (h : Context p req r x q addr cap) (shape : Layout p r x q g w)
    (filled : Filled p r x y) (mk : make p req.budget (node req r x q addr y) = some j)
    (which : j.atSite = Decision.instruction)
    (time : (position r x q y).ticks+2+3+1 < req.budget.steps)
    (paid : (position r x q y).ticks+2+3+2+3 ≤ b.steps) (d : Driver obs) :
    let u := output p req (start p req r x q addr y j)
    let n := (position r x q y).ticks+2+3+2
    let v := readyAt (code r x q) n u
    if req.oracle (req.next+1) then
      unwrap p b u .atomic = some (v,none) ∧ Separate v ∧
        v.aux 12 = some (.shared (.mutex 1)) ∧ v.aux 17 = some (.shared (.atomic 2)) ∧
        v.aux 14 = none ∧ v.data.next = req.next+2
    else
      ∃ z, unwrap p b u .atomic = some (z,some (number 2 .U8)) ∧ Separate z ∧
        z.ctrl.ticks = n+3 ∧ z.aux 12 = none ∧ z.aux 14 = none ∧ z.data.next = req.next+2 := by
  obtain ⟨_,_,_,_,sep,mu,_,answer,_,_,pos⟩ := completed h shape mk which time d
  obtain ⟨fit,one,two,three⟩ := occupied h shape filled mk which
  have scan := (sites h shape.options).2.2.2.2.2
  obtain ⟨_,_,_,_,_,layout⟩ := OptionStep.scanned scan
  intro u n v
  split
  next yes =>
    rw [if_pos yes] at answer
    have path := OptionStep.grant fit pos layout paid
    obtain ⟨ran,clean⟩ := unwrapOk (h := EchoShared.counter 2 3) path sep answer rfl
      (by decide) one two three
    exact ⟨ran,clean,mu,rfl,rfl,rfl⟩
  next no =>
    rw [if_neg no] at answer
    have path := OptionStep.refuse (b := b) fit pos layout paid
    obtain ⟨ran,clean⟩ := unwrapDenied path sep answer
      (fun _ => ⟨Mutex.handle 1,mu,rfl,by decide⟩)
    exact ⟨_,ran,clean,rfl,rfl,rfl,rfl⟩

#print axioms switched
end Reader.Limit.Decision.FirstWrap.Counter
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
