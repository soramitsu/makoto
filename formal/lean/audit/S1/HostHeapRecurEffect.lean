import HostHeapRecurModel

/-! Run the guard, branch and subtraction on the argument of this
    activation. The predecessor is the exact value passed to the callee. -/
namespace Makoto.S1.HostReserve.VC.Recur
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

open Count (num ty resultTy Pool site readNum readBit writeSlot fitsNum numberLive free grantValue)

variable {p : Schema.Program} {f : Func} {h : Header} {s : Scope} {r : Pool}
  {i id t : Nat} {ids : List Nat} {grant : Bool} {obs : Obs} {x : Machine.Choice obs}

theorem compared (ok : Layout p f h) :
    site p (initial s h r i) guardOp grant x =
      .ok {data := tested s h r i} := by
  apply Count.plain rfl rfl rfl _ rfl
  let a := (initial s h r i).calls.live.store
  have left : readOperand a (.Copy 0) = some (num i,a) := readNum rfl
  have lit : readOperand a (.Const (.Int "0" .Usize)) = some (num 0,a) := by cbv
  have op : Calls.inside f a guardOp = .ok {data := (tested s h r i).calls.live.store} := by
    have put : Full.assign a ⟨1,[]⟩ (bit (decide (0 < i))) =
        some (tested s h r i).calls.live.store :=
      writeSlot (prior := Full.empty) rfl (by simp [Full.empty,Full.Value.owners,Full.Kind.owns])
        (by simp [bit,Full.Value.live,Full.Value.every,filled])
    simp only [guardOp,Calls.inside,Full.perform,compute,left,lit,Count.positive,put,must,bind,
      Except.bind,pure,Except.pure]
  unfold a guardOp at op
  simp only [Calls.perform,guardOp,show (initial s h r i).calls.live.fid = h.fid from rfl,ok.index,
    must,bind,Except.bind,op]
  rfl

theorem branched (ok : Layout p f h) :
    site p (tested s h r i) h.kind grant x =
      .ok {data := tested s h r i,advice := {condition := decide (0 < i)}} := by
  have read : readOperand (tested s h r i).calls.live.store (.Copy 1) =
      some (bit (decide (0 < i)),(tested s h r i).calls.live.store) := readBit rfl
  have ran : Calls.perform p (tested s h r i).calls h.kind =
      .ok {data := (tested s h r i).calls,advice := {condition := decide (0 < i)}} := by
    simp only [Calls.perform,Header.kind,show (tested s h r i).calls.live.fid = h.fid from rfl,
      ok.index,must,bind,Except.bind,Calls.inside,Full.perform,Full.branch,read]
    rfl
  simp only [site,HostReserve.perform,show HostReserve.marked p h.kind = false from rfl,
    Bool.false_eq_true,if_false,HostBox.perform,show HostBox.marked p h.kind = false from rfl,
    Machine.perform,show Machine.marked p h.kind = false from rfl,attach,ran]
  rfl

theorem decreased (ok : Layout p f h) (bound : i < 2^64) :
    site p (tested s h r (i+1)) dec grant x =
      .ok {data := computed s h r i} := by
  apply Count.plain rfl rfl rfl _ rfl
  let a := (tested s h r (i+1)).calls.live.store
  have read : readOperand a (.Copy 0) = some (num (i+1),a) := readNum rfl
  have one : readOperand a (.Const (.Int "1" .Usize)) = some (num 1,a) := by cbv
  have put : Full.assign a ⟨3,[]⟩ (num i) = some (computed s h r i).calls.live.store :=
    writeSlot (prior := Full.empty) rfl (by simp [Full.empty,Full.Value.owners,Full.Kind.owns])
      (numberLive _)
  have op : Calls.inside f a dec = .ok {data := (computed s h r i).calls.live.store} := by
    simp only [dec,Calls.inside,Full.perform,compute,read,one,Count.difference bound,put,must,bind,
      Except.bind,pure,Except.pure]
  unfold a dec at op
  simp only [Calls.perform,dec,show (tested s h r (i+1)).calls.live.fid = h.fid from rfl,
    ok.index,must,bind,Except.bind,op]
  rfl

#print axioms compared
#print axioms branched
#print axioms decreased

end Makoto.S1.HostReserve.VC.Recur
