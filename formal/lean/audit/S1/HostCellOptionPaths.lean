import HostCellOptionStart

/-! Prove the exact control result and charge of every funded
    option branch. The grant path includes the zero-tick block pop.
    The atomic refusal includes the drop of the earlier mutex. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.OptionStep
open Schema Raw.Full SharedCells
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192

variable {obs : Machine.Obs} {p : Schema.Program} {b : Raw.Budget}
    {u : Node obs} {k : Tasks.Kind} {code : Raw.Block} {pc n : Nat}
    {a d r loc last : Span}

theorem lastMove (ok : Loaded p u) (ctrl : u.ctrl = frame code (pc+1) (n+2))
    (sites : Layout k code pc a d r loc last) (room : n+3 ≤ b.steps) :
    advance p b u (finalOp k) = some (frame code (pc+2) (n+3)) := by
  apply fired .next ok ctrl sites.finish (by cases k <;> rfl) (by omega)
  have enough : ¬ n+2+1 > b.steps := by omega
  simp only [Raw.step,frame,Raw.dispatch,Raw.machine,Raw.advance,sites.finish,Option.map_some,
    Raw.fetch,Raw.locking,move,Bool.false_and,Bool.false_eq_true,ite_false,enough,Raw.plan]
  rfl

theorem grant (ok : Loaded p u) (ctrl : u.ctrl = frame code pc n)
    (sites : Layout k code pc a d r loc last) (room : n+3 ≤ b.steps) :
    unwrapPath p b u k true = some (frame code (pc+2) (n+3)) := by
  have entry := splitAt (b := b) ok ctrl sites (by omega) true
  let z := arm code pc (n+1) (yesBody k a) 0
  let w := arm code pc (n+2) (yesBody k a) 1
  have step : Raw.step Raw.machine p b {} z = ⟨.next,.running,w⟩ := by
    have enough : ¬ n+1+1 > b.steps := by omega
    simp only [z,arm,Raw.step,Raw.dispatch,yesBody,Raw.machine,Raw.advance,
      List.getElem?_cons_zero,Option.map_some,Raw.fetch,Raw.locking,Bool.false_and,
      Bool.false_eq_true,if_false,enough]
    rfl
  have pop : Raw.step Raw.machine p b {} w =
      ⟨.pop,.running,frame code (pc+1) (n+2)⟩ := by rfl
  have aligned : Loaded p {u with ctrl := frame code (pc+1) (n+2)} :=
    ⟨ok.source,ok.fid,ok.clear,ok.shape⟩
  change advance p b u (switchOp k) (pick true) = some z at entry
  simp only [unwrapPath,entry,Option.bind_eq_bind,Option.bind_some,if_true,step,pop]
  exact lastMove aligned rfl sites room

theorem refuse (ok : Loaded p u) (ctrl : u.ctrl = frame code pc n)
    (sites : Layout k code pc a d r loc last) (room : n+denialCost k ≤ b.steps) :
    unwrapPath p b u k false =
      some (arm code pc (n+denialCost k) (noBody k d r) (noBody k d r).length) := by
  have enough : n+2 ≤ b.steps := by cases k <;> simp only [denialCost] at room <;> omega
  have entry := splitAt (b := b) ok ctrl sites (by omega) false
  have cost : ¬ n+1+1 > b.steps := by omega
  cases k with
  | mutex =>
    simp only [unwrapPath,entry,Option.bind_eq_bind,Option.bind_some,Bool.false_eq_true,
      if_false,Raw.step,arm,Raw.dispatch,noBody,refusal,Raw.machine,Raw.advance,
      List.getElem?_cons_zero,Option.map_some,Raw.fetch,Raw.locking,Bool.false_and,cost]
    rfl
  | atomic =>
    have extra : ¬ n+1+1+1 > b.steps := by simp only [denialCost] at room;omega
    simp [unwrapPath,entry,arm,Raw.step,Raw.dispatch,noBody,refusal,Raw.machine,
      Raw.advance,Raw.fetch,Raw.locking,cost,extra,Raw.act,Raw.plan,Raw.atom,denialCost,guard]

#print axioms lastMove
#print axioms grant
#print axioms refuse
end Makoto.S1.HostLive.StaticFlow.CellStep.OptionStep
