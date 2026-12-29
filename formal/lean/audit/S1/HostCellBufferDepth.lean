import HostCellParserProgram
import EchoWorkerCapture

/-! A nested callback receives only the worker's remaining steps and
    call depth. Its first operation needs another activation for record.
    Arguments are lent and checked before the depth test. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Buffer
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open EchoLock.Record
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {fp gp : Spans}
    {r s x y : Int} {b : Raw.Budget} {n : Nat}

theorem depthLimit (h : Shape p f g fp gp) (depth : b.depth = 1) :
    Calls.perform p (outer (EchoLock.stats r s) x y b) callKind = .error .limit := by
  have op : Calls.opOf g = none := by simp [Calls.opOf,h.helperCode]
  have noOutput : Calls.output g none paramsIn [] = none := by simp [Calls.output,h.helperCode]
  have no : Calls.readTarget g none paramsIn [] = false := by simp [Calls.readTarget,h.helperCode]
  let a := outer (EchoLock.stats r s) x y b
  have room : a.room = 0 := by simp [a,EchoLock.Record.outer,depth]
  have loan : Calls.lend p (Calls.elems p g) a.live.store 0 g.params paramsIn =
      some ([EchoLock.stats r s,word x,word y],[],targets,EchoLock.Record.store empty x y) := transfer h
  change Calls.perform p a (.Call none (.Fn 16) paramsIn []) = _
  simp only [Calls.perform,show a.live.fid = 13 from rfl,h.root,must,bind,Except.bind]
  change Calls.reach p a none 16 paramsIn [] = _
  simp only [Calls.reach,h.helper,must,bind,Except.bind,op,noOutput,no,Bool.false_eq_true,ite_false]
  simp only [Calls.call,h.helper,must,bind,Except.bind,h.sig,loan,require,room]
  rfl

theorem rejected (h : Shape p f g fp gp) (hr : Word r) (hs : Word s)
    (hx : Word x) (hy : Word y) (depth : b.depth = 1) :
    Calls.enter p 13 [EchoLock.stats r s,word x,word y] b (n+1) =
      .rejected .limit 0 1 := by
  let c : Parser.Cursor := ⟨Raw.start Raw.machine 13 (closureCode fp),[],0⟩
  let a := outer (EchoLock.stats r s) x y b
  have start : Raw.beginAt Raw.machine p 13 = some c := by simp [Raw.beginAt,h.root,h.rootCode,c]
  have boot : Calls.boot f 13 (EchoLock.Record.store (EchoLock.stats r s) x y) b = a := by
    simp only [Calls.boot,Calls.viewsOf,Calls.loansOf,Calls.mutsOf,h.rootParams]
    rfl
  have eff : effectAt Raw.machine Calls.engine p f a c.live.stack =
      .error .limit := depthLimit h depth
  simp only [Calls.enter,show ¬ b.depth = 0 by omega,ite_false,start,h.root,
    startStore h hr hs hx hy,boot]
  rw [drive]
  simp only [eff]
  split <;> rfl

def residual (c : Parser.Cursor) : Raw.Budget :=
  ⟨root.budget.steps - (c.ticks+1),root.budget.depth - (c.saved.length+1)⟩

theorem remaining {c : Parser.Cursor} (below : c.saved.length = 1)
    (room : c.ticks < 64) (next : Raw.Window) (tail : Raw.Spine Raw.Window) :
    (residual c).depth = 1 ∧
    EchoLock.Context.budget (EchoLock.suspended c next tail) (residual c) = root.budget := by
  refine ⟨by rw [residual,below]; rfl,?_⟩
  have eq : c.ticks + 1 + (64 - (c.ticks+1)) = 64 := by omega
  simp only [EchoLock.Context.budget,EchoLock.suspended,residual,below,root,eq]

#print axioms depthLimit
#print axioms rejected
#print axioms remaining
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Buffer
