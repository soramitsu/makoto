import LoanMachineStage
import LoanMachineStack

/-! Shadow state and executable transitions. The stack stores suspended
frames, not precomputed replies. A pop runs the borrowed procedure on the
current, possibly changed frame before performing the matching write-back. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint
open CoreVC.Native
set_option autoImplicit false
set_option maxHeartbeats 4000000

structure Active where
  id : Nat
  frame : Frame

structure Saved where
  id : Nat
  base : Frame
  plan : Mixed.Plan
  key : Key

structure Memory where
  current : Active
  saved : List Saved

structure Choice where
  inner : Sequence.Orders
  outer : List Loan → List Loan

def Allowed (o : Choice) :=
  Sequence.Allowed o.inner ∧ ∀ ls, List.Perm ls (o.outer ls)

def plain : Choice := ⟨Sequence.plain,id⟩
theorem ordinary : Allowed plain := ⟨Sequence.ordinary,fun _ => .refl _⟩

def act (d : Sequence.Env) (r : Route) (o : Choice) (m : Memory) :
    Machine.Label → Option Memory
  | .silent => some m
  | .push j xs => do
    let q := r m.current.id j xs
    let (base,entry) ← Mixed.prepare m.current.frame q
    return ⟨⟨q.id,entry⟩,⟨m.current.id,base,q,(j,xs)⟩ :: m.saved⟩
  | .pop e => do
    let a :: stack := m.saved | none
    guard (a.key = (e.target,e.args) ∧ a.plan.id = m.current.id)
    let out ← Sequence.simulate d o.inner (d.rank a.plan.id+1) a.plan.id m.current.frame
    let t ← Mixed.finish {a.plan with loans := o.outer a.plan.loans} a.base out .unit
    return ⟨⟨a.id,t⟩,stack⟩

/-- Each suspended caller has a real preparation witness. Current inputs
may have changed, but preserve all outstanding shapes and shared access. -/
inductive Safe (d : Sequence.Env) (r : Route) (allow : Nat → Prop) (root : Active) :
    List Key → Memory → Prop where
  | base {f s} : allow root.id → d.lookup root.id = some f →
      Starts d.toWorld f root.frame → Starts d.toWorld f s →
      Returns f.formals root.frame s → Safe d r allow root [] ⟨⟨root.id,s⟩,[]⟩
  | child {ks i s stack j xs q f g t} :
      Safe d r allow root ks ⟨⟨i,s⟩,stack⟩ →
      q = r i j xs → d.lookup i = some f → d.lookup q.id = some g → allow q.id →
      Prepared d f g q s → Starts d.toWorld g t → Returns g.formals (arguments q s) t →
      Safe d r allow root ((j,xs) :: ks)
        ⟨⟨q.id,t⟩,⟨i,Mixed.caller s q,q,(j,xs)⟩ :: stack⟩

variable {d : Sequence.Env} {r : Route} {allow : Nat → Prop} {root : Active}
  {ks : List Key} {m : Memory} {f : Proc} {i : Nat} {s t : Frame} {stack : List Saved}

theorem Safe.current (h : Safe d r allow root ks m) :
    allow m.current.id ∧ ∃ g, d.lookup m.current.id = some g ∧ Starts d.toWorld g m.current.frame := by
  cases h with
  | base admitted lookup _ start _ => exact ⟨admitted,_,lookup,start⟩
  | child _ _ _ lookup admitted _ start _ => exact ⟨admitted,_,lookup,start⟩

theorem Safe.start (h : Safe d r allow root ks ⟨⟨i,s⟩,stack⟩) (lookup : d.lookup i = some f) :
    Starts d.toWorld f s := by
  obtain ⟨_,_,found,ok⟩ := h.current
  cases found.symm.trans lookup
  exact ok

theorem Safe.advance (h : Safe d r allow root ks ⟨⟨i,s⟩,stack⟩) (lookup : d.lookup i = some f)
    (start : Starts d.toWorld f t) (kept : Returns f.formals s t) :
    Safe d r allow root ks ⟨⟨i,t⟩,stack⟩ := by
  cases h with
  | base valid target fromRoot _ prev =>
    cases target.symm.trans lookup
    exact .base valid target fromRoot start (prev.trans kept)
  | child parent chosen caller target valid stage _ prev =>
    cases target.symm.trans lookup
    exact .child parent chosen caller target valid stage start (prev.trans kept)

#print axioms Safe.advance
end Makoto.S1.Loans.Nested.Borrow.Joint
