import HostTaskPeak

/-! Each raw transition spends at least one unit of the machine
    rank. At the current peak tier, each such unit can also finance
    a full new worker of any strictly lower tier. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
open Raw
variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {xs : List Stmt} {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}
variable {s z : Raw.Config Window} {a : Advice} {v : Raw.Frame Window}
    {k out : Spine Window} {c : Cont Window} {root : Raw.Block} {l : Raw.Loop}
variable {h : Nat → Nat} {op : Raw.Op} {q u child : Node obs}

def allowance (b : Raw.Budget) (i : Nat) := credit {b with steps := 10 * b.steps + 3} i

def measure (h : Nat → Nat) (b : Raw.Budget) (s : Raw.Config Window) :=
  Raw.rank b s * (allowance b (peak h s) + 1) + 1

def purse (h : Nat → Nat) (b : Raw.Budget) (q : Node obs) := measure h b q.ctrl

theorem initialMeasure (begin : Raw.beginAt Raw.machine p i = some s) (h : Nat → Nat)
    (b : Raw.Budget) : measure h b s = allowance b (h i + 1) := by
  unfold Raw.beginAt at begin
  cases found : p.fns[i]? with
  | none => simp [found] at begin
  | some f =>
    cases body : f.body with
    | none => simp [found,body] at begin
    | some root =>
      simp [found,body] at begin
      subst s
      simp only [measure,Raw.rank,Raw.charge,Raw.start,Raw.bill,Raw.cost,List.map_cons,List.map_nil,
        List.sum_cons,List.sum_nil,Nat.add_zero,Nat.sub_zero,peak,suspended,Nat.max_eq_left (Nat.zero_le _)]
      rfl

theorem payable (drop : Raw.rank b z < Raw.rank b s) (levels : peak h z ≤ peak h s) :
    measure h b z + allowance b (peak h s) < measure h b s := by
  have creditBound : allowance b (peak h z) ≤ allowance b (peak h s) := mono _ levels
  have pay := Nat.mul_le_mul (Nat.succ_le_of_lt drop) (Nat.le_refl (allowance b (peak h s)+1))
  rw [Nat.succ_mul] at pay
  have same := Nat.mul_le_mul_left (Raw.rank b z) (Nat.add_le_add_right creditBound 1)
  unfold measure
  omega

inductive Passage (p : Schema.Program) (b : Raw.Budget) :
    Raw.Config Window → Raw.Config Window → Prop where
  | one {s : Raw.Config Window} {a : Advice}
      (go : Raw.continuing (Raw.step Raw.machine p b a s).status = true) :
      Passage p b s (Raw.step Raw.machine p b a s).state
  | join {s t z : Raw.Config Window} (left : Passage p b s t) (right : Passage p b t z) :
      Passage p b s z

theorem Passage.source (path : Passage p b s z) (src : Sourced p s) : Sourced p z := by
  induction path with
  | one => exact src.step
  | join _ _ l r => exact r (l src)

theorem Passage.rank (path : Passage p b s z) : Raw.rank b z < Raw.rank b s := by
  induction path with
  | one go => exact Raw.decreases _ _ _ _ _ go
  | join _ _ l r => exact Nat.lt_trans r l

theorem Passage.peak (path : Passage p b s z) (ok : Suitable p h) (src : Sourced p s) :
    Levels.peak h z ≤ Levels.peak h s := by
  induction path with
  | one => exact src.peak ok
  | join first _ l r => exact Nat.le_trans (r (first.source src)) (l src)

theorem Passage.spend (path : Passage p b s z) (ok : Suitable p h) (src : Sourced p s) :
    measure h b z < measure h b s :=
  Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (payable path.rank (path.peak ok src))

#print axioms initialMeasure
#print axioms payable
#print axioms Passage.source
#print axioms Passage.rank
#print axioms Passage.peak
#print axioms Passage.spend
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
