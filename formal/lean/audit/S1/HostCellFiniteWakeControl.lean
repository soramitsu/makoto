import HostCellWorkerFinish
import HostCellFiniteCurrent

/-! The nonzero parent arm consumes site 56 before dropping the two
    worker handles. Its wake target is carried separately from Tasks.Action. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Wake
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open WorkerTurn
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {g : Func} {z child w : Start}
  {b : EchoStart.Body} {loc : Nat → Span} {sites : EchoCounter.Site → Stmt}
  {t : Store} {x : Int} {sp : Span}

def before : List Raw.Advice := [{},{},{condition := true}]
def after : List Raw.Advice := [{},{},{},{},{}]

def atSignal (w : Start) (b : EchoStart.Body) (loc : Nat → Span) :=
  EchoStart.cursor w.ctrl.saved 23 [.block ⟨EchoClose.taken loc,0⟩,.block ⟨b.code,10⟩]

private theorem indexed (close : EchoClose.Bundle p g loc b.code sites) (n : Nat) :
    b.code[4+n]? = (EchoClose.suffix loc)[n]? := by
  rw [← List.getElem?_drop,close.suffixAt]

theorem reaches (close : EchoClose.Bundle p g loc b.code sites) (w : Start) :
    EchoStart.run p budget before (control w b) = some (atSignal w b loc) := by
  have at53 : b.code[7]? = _ := indexed close 3
  have at54 : b.code[8]? = _ := indexed close 4
  have at55 : b.code[9]? = _ := indexed close 5
  simp only [before,WorkerTurn.control,EchoStart.run,EchoStart.cursor,Raw.step,Raw.dispatch,
    Raw.machine,Raw.advance,Option.map_some,Nat.reduceAdd,Raw.fetch,
    Bool.and_false,ite_false,Bool.false_eq_true,at53,at54,at55,
    EchoClose.suffix,List.getElem?_cons_succ,
    List.getElem?_cons_zero,Raw.plan,Raw.atom,Raw.act,Raw.moving,Raw.Config.set,
    EchoClose.keep,EchoClose.test,budget,
    Nat.not_lt_of_ge (by decide : 21 ≤ 128),
    Nat.not_lt_of_ge (by decide : 22 ≤ 128),
    Nat.not_lt_of_ge (by decide : 23 ≤ 128)]
  rfl

private theorem leaf (ok : EchoClose.unpark g = true) : g.body = none := by
  unfold EchoClose.unpark at ok
  split at ok <;> try contradiction
  simp only [Bool.and_eq_true,Option.isNone_iff_eq_none] at ok
  exact ok.1.1.1.1.2

theorem returns (d : Child.Dispatch p g b z budget cells 1 1 child w)
    (close : EchoClose.Bundle p g loc b.code sites) :
    ∃ up next : Raw.Frame Raw.Window,
      w.ctrl.saved = [up] ∧ up.fid = 14 ∧ next.fid = 14 ∧
      EchoStart.run p budget after (atSignal w b loc) = some ⟨up,[],27⟩ ∧
      Raw.step Raw.machine p budget {} ⟨up,[],27⟩ = ⟨.ret,.returned,⟨next,[],28⟩⟩ := by
  obtain ⟨_,args,c,v,_,_,_,frame,_,last⟩ := d.controls
  have saved : w.ctrl.saved = [EchoClosure.caller args c v 1] := by rw [frame]; rfl
  refine ⟨_,EchoClosure.caller args c v 2,saved,rfl,rfl,?_,last 27 (by decide)⟩
  obtain ⟨f,idx,ok⟩ := close.signal
  have at57 : b.code[10]? = _ := indexed close 6
  have at58 : b.code[11]? = _ := indexed close 7
  have at59 : b.code[12]? = _ := indexed close 8
  simp only [after,atSignal,saved,EchoStart.run,EchoStart.cursor,Raw.step,Raw.dispatch,
    Raw.machine,Raw.advance,Option.map_some,Nat.reduceAdd,Raw.fetch,
    Bool.and_false,ite_false,Bool.false_eq_true,at57,at58,at59,
    List.getElem?_nil,Option.map_none,EchoClose.suffix,List.getElem?_cons_succ,
    List.getElem?_cons_zero,Raw.plan,Raw.atom,Raw.act,Raw.moving,Raw.Config.set,
    EchoClose.taken,EchoClose.notify,Raw.invoke,idx,leaf ok,budget,
    Nat.not_lt_of_ge (by decide : 24 ≤ 128),
    Nat.not_lt_of_ge (by decide : 25 ≤ 128),
    Nat.not_lt_of_ge (by decide : 26 ≤ 128),
    Nat.not_lt_of_ge (by decide : 27 ≤ 128)]

#print axioms reaches
#print axioms returns
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Wake
