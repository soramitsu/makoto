import LoanMachineEffect

/-! Product execution. A step uses the actual scalar reducer and acts on
its label. Orders are chosen afresh at every transition. Prefixes carry no
proof of safety, matching stacks, completion, or correctness of a callee. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint
open CoreVC.Native
set_option autoImplicit false
set_option maxHeartbeats 4000000

structure Config where
  scalar : Machine.Config
  memory : Memory

def step (p : Schema.Program) (d : Sequence.Env) (r : Route) (o : Choice) (c : Config) :
    Option (Machine.Label × Config) := do
  let (l,b) ← Machine.step p c.scalar
  let a ← act d r o c.memory l
  return (l,⟨b,a⟩)

inductive Prefix (p : Schema.Program) (d : Sequence.Env) (r : Route) (c : Config) :
    Nat → Config → Prop where
  | nil : Prefix p d r c 0 c
  | snoc {j b z l o} : Prefix p d r c j b → Allowed o →
      step p d r o b = some (l,z) → Prefix p d r c (j+1) z

def Aligned (d : Sequence.Env) (r : Route) (allow : Nat → Prop) (root : Active) (c : Config) :=
  Safe d r allow root (pendingCalls c.scalar.stack) c.memory

structure Edge (p : Schema.Program) (d : Sequence.Env) (r : Route) (c : Config)
    (l : Machine.Label) (z : Config) : Prop where
  scalar : Machine.step p c.scalar = some (l,z.scalar)
  contract : Machine.Valid p l
  memory : Effect d r l c.memory z.memory
  orders : ∀ o, Allowed o → step p d r o c = some (l,z)

inductive Finishes (p : Schema.Program) (d : Sequence.Env) (r : Route)
    (allow : Nat → Prop) (root : Active) (t : Bridge.State) (u : Frame) :
    Config → Nat → Prop where
  | done : Safe d r allow root [] ⟨⟨root.id,u⟩,[]⟩ →
      Finishes p d r allow root t u ⟨⟨[],t⟩,⟨⟨root.id,u⟩,[]⟩⟩ 0
  | next {c l z n} : Aligned d r allow root c → Edge p d r c l z →
      Finishes p d r allow root t u z n → Finishes p d r allow root t u c (n+1)

variable {p : Schema.Program} {d : Sequence.Env} {r : Route} {allow : Nat → Prop}
  {root : Active} {t : Bridge.State} {u : Frame} {a : Machine.Config} {c z b : Config}
  {n m : Nat} {l : Machine.Label} {o : Choice}

theorem lift (all : Sequence.Entire d) (fit : Compatible p d r allow)
    (h : Machine.Finishes p t a n) {s : Memory}
    (safe : Safe d r allow root (pendingCalls a.stack) s) :
    ∃ u, Finishes p d r allow root t u ⟨a,s⟩ n := by
  induction h generalizing s with
  | halted =>
    cases safe with
    | base admitted lookup first last kept =>
      exact ⟨_,.done (.base admitted lookup first last kept)⟩
  | next st valid _ ih =>
    obtain ⟨s',after,eff,go⟩ := advance all fit (balance st) valid safe
    obtain ⟨u,tail⟩ := ih after
    refine ⟨u,.next safe ⟨st,valid,eff,?_⟩ tail⟩
    intro order permitted
    simp [step,st,go order permitted]

theorem Prefix.project (path : Prefix p d r c m z) : Machine.Prefix p c.scalar m z.scalar := by
  induction path with
  | nil => exact .nil
  | snoc _ _ edge ih =>
    obtain ⟨⟨label,next⟩,st,rest⟩ := Option.bind_eq_some_iff.mp edge
    obtain ⟨_,_,last⟩ := Option.bind_eq_some_iff.mp rest
    cases last
    exact .snoc ih st

theorem Finishes.consume (h : Finishes p d r allow root t u c n) (path : Prefix p d r c m z) :
    ∃ k, n = m+k ∧ Finishes p d r allow root t u z k := by
  induction path with
  | nil => exact ⟨n,(Nat.zero_add n).symm,h⟩
  | snoc _ allowed edge ih =>
    obtain ⟨_,_,rest⟩ := ih
    cases rest with
    | done => contradiction
    | next _ verified remaining =>
      obtain ⟨_,_⟩ := Prod.mk.inj (Option.some.inj (edge.symm.trans (verified.orders _ allowed)))
      subst_vars
      exact ⟨_,by omega,remaining⟩

theorem Finishes.reachable (h : Finishes p d r allow root t u c n)
    (path : Prefix p d r b m c) :
    Prefix p d r b (m+n) ⟨⟨[],t⟩,⟨⟨root.id,u⟩,[]⟩⟩ := by
  induction h generalizing m with
  | done => exact path
  | next _ edge _ ih =>
    rw [← Nat.add_assoc,Nat.add_right_comm]
    exact ih (.snoc path ordinary (edge.orders _ ordinary))

theorem Finishes.agree (h : Finishes p d r allow root t u c n)
    (one : Prefix p d r c m b) (two : Prefix p d r c m z) : b = z := by
  induction one generalizing z with
  | nil => cases two; rfl
  | snoc start ok edge ih =>
    cases two with
    | snoc other ok' edge' =>
      cases ih other
      obtain ⟨_,_,rest⟩ := h.consume start
      cases rest with
      | done => contradiction
      | next _ verified _ =>
        have eq := Option.some.inj ((edge.symm.trans (verified.orders _ ok)).trans
          ((verified.orders _ ok').symm.trans edge'))
        exact (Prod.mk.inj eq).2

#print axioms lift
#print axioms Prefix.project
#print axioms Finishes.consume
#print axioms Finishes.reachable
#print axioms Finishes.agree
end Makoto.S1.Loans.Nested.Borrow.Joint
