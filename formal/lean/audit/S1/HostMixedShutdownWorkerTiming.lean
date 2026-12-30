import HostMixedShutdownWorkerCost

/-! The two saturating counters each cost six or seven ticks.
    The clamp takes four and publishing the pair takes two.
    Calling the helper and returning twice adds three. -/
namespace Makoto.S1.EchoLock.Record.Clock
open Schema Raw Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {c : C} {P : Nat → Prop}
    {xs ys : Raw.Block} {t i lo hi u v : Nat} {sp : Span} {k : K}
    {up : Raw.Frame Raw.Block} {test : Operand} {stmt : Stmt}

variable {f g : Func} {fp gp : Spans}

theorem cons {tail : Raw.Block} (simple : direct stmt.kind) (rest : Cost tail lo hi) :
    Cost (stmt :: tail) (lo+1) (hi+1) := by
  rw [Nat.add_comm lo,Nat.add_comm hi]
  exact append (single simple) rest

theorem increment (loc : Spans) (i a field arg : Nat) :
    Cost (counter loc i a field arg) 6 7 := by
  unfold counter
  refine cons trivial (cons trivial (cons trivial ?_))
  refine append (xs := [⟨.If (.Copy (a+2))
      [⟨loadKind (a+4) field,i+4,loc (i+4)⟩,⟨addKind (a+3) (a+4) arg,i+5,loc (i+5)⟩]
      [⟨maxKind (a+3),i+6,loc (i+6)⟩],i+3,loc (i+3)⟩])
      (ys := [⟨copyKind (a+5) (a+3),i+7,loc (i+7)⟩]) (lo := 2) (hi := 3)
      (u := 1) (v := 1) ?_ (single trivial)
  exact branch (lo := 2) (hi := 2) (u := 1) (v := 1)
    (cons trivial (single trivial)) (single trivial)

theorem body (loc : Spans) : Cost (prefixCode loc) 18 20 := by
  have upper : Cost (clamp loc) 4 4 := by
    unfold clamp
    refine cons trivial ?_
    refine append (xs := [⟨.If (.Copy 15) [⟨copyKind 16 14,18,loc 18⟩]
      [⟨copyKind 16 8,19,loc 19⟩],17,loc 17⟩]) (ys := [⟨copyKind 17 16,20,loc 20⟩])
      (lo := 2) (hi := 2) (u := 1) (v := 1) ?_ (single trivial)
    exact branch (lo := 1) (hi := 1) (u := 1) (v := 1) (single trivial) (single trivial)
  have publish : Cost (writes loc) 2 2 := cons trivial (single trivial)
  exact append (append (append (increment loc 0 3 0 1) (increment loc 8 9 1 2)) upper) publish

def Range (n : Nat) := 21 ≤ n ∧ n ≤ 23

theorem restore (low : 19 ≤ t) (high : t ≤ 21) :
    Returns p b (cursor (ready fp) [.block [⟨.Return none,23,gp 23⟩]] t) Range := by
  apply before
  intro a
  simp only [Raw.step,dispatch,cursor,source,uncons,fetch,locking,Bool.false_and,
    Bool.false_eq_true,ite_false,Raw.plan]
  split
  · simp [Next,stop,continuing]
  split
  · simp [Next,act,stop,continuing]
  change Returns p b ⟨ready fp,[],t+1⟩ Range
  apply before
  intro a
  simp only [Raw.step,dispatch,ready,source,uncons,fetch,locking,Bool.false_and,
    Bool.false_eq_true,ite_false,Raw.plan]
  split
  · simp [Next,stop,continuing]
  split
  · simp [Next,act,stop,continuing]
  change Raw.Status.returned = .returned → Range (t+1+1)
  intro _
  unfold Range
  omega

theorem callback (h : Shape p f g fp gp) :
    Returns p b ⟨Raw.start source 13 (closureCode fp),[],0⟩ Range := by
  apply before
  intro a
  simp only [Raw.step,dispatch,Raw.start,closureCode,source,id_eq,uncons,fetch,locking,
    Bool.false_and,Bool.false_eq_true,ite_false,Raw.plan,callKind,invoke,h.helper,h.helperCode]
  split
  · simp [Next,stop,continuing]
  split
  · simp [Next,act,stop,continuing]
  simp only [act]
  split
  · simp [Next,continuing]
  change Returns p b (cursor (ready fp) [.block (code gp)] 1) Range
  unfold code
  refine (body gp).bound ?_
  intro i lo hi
  exact restore lo hi

#print axioms cons
#print axioms increment
#print axioms body
#print axioms restore
#print axioms callback

end Makoto.S1.EchoLock.Record.Clock
