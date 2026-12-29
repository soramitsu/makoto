import HostCellWorkerProgram

/-! Follow the original worker and caller windows through both returns.
    The false arm at site 55 leaves an empty block to pop. It costs
    one control step but no source tick. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.WorkerTurn
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {g : Func} {z child w : Start}
  {b : EchoStart.Body} {loc : Nat → Span} {sites : EchoCounter.Site → Stmt}

def tailPlan : List Raw.Advice := [{},{},{condition := false},{},{},{},{}]

theorem tailControl (close : EchoClose.Bundle p g loc b.code sites) (up : Raw.Frame Raw.Window) :
    EchoStart.run p root.budget tailPlan (EchoStart.cursor [up] 20 [.block ⟨b.code,7⟩]) =
      some ⟨up,[],26⟩ := by
  have at53 : b.code[7]? = (EchoClose.suffix loc)[3]? := by
    rw [show 7 = 4 + 3 from rfl,← List.getElem?_drop,close.suffixAt]
  have at54 : b.code[8]? = (EchoClose.suffix loc)[4]? := by
    rw [show 8 = 4 + 4 from rfl,← List.getElem?_drop,close.suffixAt]
  have at55 : b.code[9]? = (EchoClose.suffix loc)[5]? := by
    rw [show 9 = 4 + 5 from rfl,← List.getElem?_drop,close.suffixAt]
  have at57 : b.code[10]? = (EchoClose.suffix loc)[6]? := by
    rw [show 10 = 4 + 6 from rfl,← List.getElem?_drop,close.suffixAt]
  have at58 : b.code[11]? = (EchoClose.suffix loc)[7]? := by
    rw [show 11 = 4 + 7 from rfl,← List.getElem?_drop,close.suffixAt]
  have at59 : b.code[12]? = (EchoClose.suffix loc)[8]? := by
    rw [show 12 = 4 + 8 from rfl,← List.getElem?_drop,close.suffixAt]
  simp only [tailPlan,EchoStart.run,EchoStart.cursor,Raw.step,Raw.dispatch,
    Raw.machine,Raw.advance,Option.map_some,Nat.reduceAdd,Raw.fetch,
    Bool.and_false,ite_false,Bool.false_eq_true,at53,at54,at55,at57,at58,at59,
    List.getElem?_nil,Option.map_none,EchoClose.suffix,List.getElem?_cons_succ,List.getElem?_cons_zero,Raw.plan,Raw.atom,
    Raw.act,Raw.moving,Raw.Config.set,EchoClose.keep,EchoClose.test,
    show root.budget.steps = 64 from rfl,
    Nat.not_lt_of_ge (by decide : 21 ≤ 64),
    Nat.not_lt_of_ge (by decide : 22 ≤ 64),
    Nat.not_lt_of_ge (by decide : 23 ≤ 64),
    Nat.not_lt_of_ge (by decide : 24 ≤ 64),
    Nat.not_lt_of_ge (by decide : 25 ≤ 64),
    Nat.not_lt_of_ge (by decide : 26 ≤ 64)]

theorem returns (d : Child.Dispatch p g b z root.budget cells 1 0 child w)
    (close : EchoClose.Bundle p g loc b.code sites) :
    ∃ up next : Raw.Frame Raw.Window,
      w.ctrl.saved = [up] ∧ up.fid = 14 ∧ next.fid = 14 ∧
      EchoStart.run p root.budget tailPlan (control w b) = some ⟨up,[],26⟩ ∧
      Raw.step Raw.machine p root.budget {} ⟨up,[],26⟩ = ⟨.ret,.returned,⟨next,[],27⟩⟩ := by
  obtain ⟨_,args,c,v,_,_,_,frame,_,last⟩ := d.controls
  have saved : w.ctrl.saved = [EchoClosure.caller args c v 1] := by rw [frame]; rfl
  refine ⟨_,EchoClosure.caller args c v 2,saved,rfl,rfl,?_,last 26 (by decide)⟩
  unfold control
  rw [saved]
  exact tailControl close _

#print axioms tailControl
#print axioms returns
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.WorkerTurn
