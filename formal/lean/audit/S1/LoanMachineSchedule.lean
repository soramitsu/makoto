import LoanMachineTotal

/-! Every scalar prefix is realized under any sequence of permitted
permutation choices. In particular no choice can prevent a well-formed
borrowed call from being reached. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint
open CoreVC.Native
set_option autoImplicit false
set_option maxHeartbeats 4000000

abbrev Schedule := Nat → Choice
def Permitted (choose : Schedule) := ∀ k, Allowed (choose k)

def follow (p : Schema.Program) (d : Sequence.Env) (r : Route)
    (choose : Schedule) (c : Config) : Nat → Option Config
  | 0 => some c
  | k+1 => do
    let pre ← follow p d r choose c k
    return (← step p d r (choose k) pre).2

variable {p : Schema.Program} {d : Sequence.Env} {r : Route} {allow : Nat → Prop}
  {root : Active} {f : Proc} {a z : Machine.Config} {t : Bridge.State} {n k : Nat}
  {u : Frame} {choose : Schedule} {c b : Config}

theorem chosen (ok : Permitted choose) (ran : follow p d r choose c k = some b) :
    Prefix p d r c k b := by
  induction k generalizing b with
  | zero => cases ran; exact .nil
  | succ k ih =>
    rw [follow] at ran
    obtain ⟨w,prev,h⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨⟨l,z⟩,edge,last⟩ := Option.bind_eq_some_iff.mp h
    cases last
    exact .snoc (ih prev) (ok k) edge

theorem Total.realizes (h : Total p d r allow root f a t n u)
    (ok : Permitted choose) (path : Machine.Prefix p a k z) :
    ∃ s, follow p d r choose (initial a root) k = some ⟨z,s⟩ ∧
      Prefix p d r (initial a root) k ⟨z,s⟩ := by
  induction path with
  | nil => exact ⟨_,rfl,.nil⟩
  | @snoc j before next label _ st ih =>
    obtain ⟨s,ran,prev⟩ := ih
    rcases (h.progress _ _ prev).2.2 with ⟨_,endState,_⟩|⟨_,l,⟨scalar,state⟩,edge⟩
    · cases endState
      contradiction
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (st.symm.trans edge.scalar))
    have take := edge.orders _ (ok j)
    exact ⟨state,by simp [follow,ran,take],.snoc prev (ok j) take⟩

theorem Total.repeat (h : Total p d r allow root f a t n u)
    (ok : Permitted choose) (path : Prefix p d r (initial a root) k b) :
    follow p d r choose (initial a root) k = some b := by
  obtain ⟨_,ran,again⟩ := h.realizes ok path.project
  exact ran.trans (congrArg some (h.deterministic _ _ _ again path))

theorem Total.schedules (h : Total p d r allow root f a t n u) (ok : Permitted choose) :
    follow p d r choose (initial a root) n = some (last root t u) ∧
    ∀ k > n, follow p d r choose (initial a root) k = none := by
  refine ⟨h.repeat ok h.complete,?_⟩
  intro k bound
  cases ran : follow p d r choose (initial a root) k with
  | none => rfl
  | some b =>
    rcases (h.progress _ _ (chosen ok ran)).2.2 with ⟨eq,_⟩|⟨lt,_⟩ <;> omega

#print axioms chosen
#print axioms Total.realizes
#print axioms Total.repeat
#print axioms Total.schedules
end Makoto.S1.Loans.Nested.Borrow.Joint
