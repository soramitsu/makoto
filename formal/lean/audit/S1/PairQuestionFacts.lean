import PairQuestions

/-! Relate the counter questions to the declarations read independently
    by the package proof. In particular, knowing only the two increments
    cannot justify assuming the postcondition without a callee proof. -/
namespace Makoto.S1.Raw.Full.PairQuestions
open Schema Goal Goal.Package StatsRefinement
set_option autoImplicit false
set_option maxHeartbeats 5000000

variable [Meaning] {p : Program} {ρ : Valuation} {g : Func} {l : Layout}
  {i k : Nat} {r s a b x y : Int} {old current lhs rhs : Term}

theorem smallerValue (left : lhs.val p ρ = .int x) (right : rhs.val p ρ = .int y) :
    (smaller lhs rhs).val p ρ = .int (min x y) := by
  rw [smaller,Term.valIte,Term.holdsLe,left,right,Image.numInt,Image.numInt]
  split <;> apply congrArg Image.int <;> omega

theorem matchesPost {t : Store} {v : Value}
    (known : Counter.declared l i g = true) (atRoot : slot t 0 = StatsRefinement.value l x y)
    (prior : old.val p ρ = .node .record [.int r,.int s])
    (now : current.val p ρ = .node .record [.int x,.int y])
    (one : lhs.val p ρ = .int a) (two : rhs.val p ρ = .int b) :
    (∀ h ∈ post l old current lhs rhs, h.holds p ρ) ↔
      Promises p g (Counter.args l r s a b) t v := by
  rw [Counter.promises known atRoot]
  have add1 : (Term.bin .add (.field l.base 0 old) lhs).val p ρ = .int (r+a) := by
    simp [prior,one,numeric]
  have add2 : (Term.bin .add (.field l.base 1 old) rhs).val p ρ = .int (s+b) := by
    simp [prior,two,numeric]
  have first : (Term.field l.base 0 current).val p ρ = .int x := by simp [now]
  have second : (Term.field l.base 1 current).val p ρ = .int y := by simp [now]
  simp only [post,invariant,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
    Term.holdsLe,Term.holdsEq,smallerValue add1 Term.valInt,smallerValue add2 first,first,second,
    Image.numInt]
  simp [Image.int]
  exact fun _ le _ => le

theorem matchesAssertion {e : Spec} {w : View}
    (ok : Counter.assertion l i k e = some (a,b))
    (atSlot : w.cur k = image (StatsRefinement.value l x y))
    (now : current.val p ρ = .node .record [.int x,.int y]) :
    (equal l current a b).holds p ρ ↔ (mean p w e).yes := by
  rw [Counter.assertion_iff ok atSlot]
  simp [equal,now,Image.int]

theorem demanded {site : Nat} {σ : Sym}
    (ok : (demand σ site l current).goal.Valid p)
    (fit : ∀ z ∈ σ.binders, Fit p false z.ty (ρ z.name))
    (facts : ∀ h ∈ σ.facts, h.holds p ρ)
    (now : current.val p ρ = .node .record [.int x,.int y]) :
    y ≤ x := by
  have h : (invariant l current).holds p ρ := ok ρ fit facts
  simpa [invariant,now] using h

#print axioms matchesPost
#print axioms matchesAssertion
#print axioms demanded
end Makoto.S1.Raw.Full.PairQuestions
