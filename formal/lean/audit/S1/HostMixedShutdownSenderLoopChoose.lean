import HostMixedShutdownSenderLoopStack

/-! A nonpositive result takes the return arm. Only the false
    branch of the signed comparison can reach the unsigned cast
    and the back edge. -/
namespace Makoto.S1.Raw.EchoBudget.Guards.SendLoop
open Schema Raw.Full Raw.Full.Goal
open HostLive.StaticFlow.CellStep
open Mutex.Accept
open WorkerTurn (Mem)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {g f : Func} {x y z : Tag}
    {s t : Store} {m u : Mem} {a : Advice} {b : Budget}
    {k : StmtKind} {i j n len : Nat} {sp : Span} {d e : Full.Change}
    {h r : Watch} {c v : Config Block} {xs ys body : Raw.Block}
    {tail : Spine Block} {l : Loop}


variable {yes no : Raw.Block} {status : Int}

theorem branch (slot : p.fns[m.calls.live.fid]? = some f)
    (flag : m.calls.live.store.locals[11]? = some (bit (decide (status ≤ 0)))) :
    HostLive.Machine.perform p m (.If (.Copy 11) yes no) =
      .ok ⟨m,{condition := decide (status ≤ 0)},none⟩ := by
  have test : Full.perform f m.calls.live.store (.If (.Copy 11) yes no) =
      .ok {data := m.calls.live.store,advice := {condition := decide (status ≤ 0)}} := by
    rw [Full.perform,Full.branch,EchoReceive.copy flag
      (EchoReceive.bitLive _) (EchoReceive.bitFree _)]
    rfl
  simp only [HostLive.Machine.perform,HostLive.Machine.marked,Bool.false_eq_true,ite_false,
    Calls.perform,slot,must,Calls.touched,Calls.moved,List.all_nil,require,ite_true,
    Calls.inside,test,bind,Except.bind]
  rfl

theorem choose (move : Event p g b c m h a v u r)
    (slot : p.fns[m.calls.live.fid]? = some f) (old : Below c)
    (atOp : c.live.stack = .block (⟨.If (.Copy 11) yes no,i,sp⟩::xs)::tail)
    (left : Flow .done yes .positive) (right : Flow .positive no .positive)
    (rest : Stack .positive (.block xs::tail)) (facts : Facts f h .checked m.calls.live.store) :
    Future p f v u r := by
  obtain ⟨op,_,state,seen⟩ := move.command atOp rfl
  cases facts with
  | @checked _ _ _ status slots past reply flag =>
    change HostLive.Machine.perform p m (.If (.Copy 11) yes no) = _ at op
    rw [branch slot flag] at op
    cases op
    change r = h at seen
    subst r
    rw [← state]
    by_cases failed : status ≤ 0
    · rw [decide_eq_true failed]
      refine arrive slot old rfl ?_ ?_ (.next left rest) .done <;> rfl
    rw [decide_eq_false failed]
    refine arrive slot old rfl ?_ ?_ (.next right rest) (.positive slots past reply (by omega)) <;> rfl

#print axioms branch
#print axioms choose
end Makoto.S1.Raw.EchoBudget.Guards.SendLoop
