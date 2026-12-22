import LoanLoopsLogic

/-! Every reachable stack configuration retains a compositional proof
of the remaining block, including each restart continuation. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck
open Control Steps Contracts
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

abbrev Stack := List (Cont (List Loop.Op))
abbrev State := Control.Config Frame (List Loop.Op) Value

inductive Pending (l : Layout) : Stack → Goal → Prop
  | done (q : Goal) : Pending l [] q
  | block {b : Code} {k : Stack} {q : Goal} :
      Pending l k q → Pending l (.block b :: k) (chain q (condition l b q))
  | restart {body : Code} {h : List Loop.Op} {j n : Nat} {k : Stack}
      {inv : Nat → Frame → Prop} {q : Goal} :
      Pending l k q →
      (∀ t, (∃ m, m < n ∧ inv m t) → condition l (.loop h j body) q t) →
      Pending l (.restart h j body :: k) (leave j n q inv)

def Holds (l : Layout) : State → Prop
  | .enter c k s _ => ∃ q, condition l c q s ∧ Pending l k q
  | .unwind r k => ∃ q, q r.label r.state ∧ Pending l k q

variable {p : Schema.Program} {l : Layout} {o : Nat → Choice} {z w : State}

theorem unwind {r : Done Frame Value} {k : Stack} (ok : Holds l (.unwind r k))
    (edge : tick (machine p) o (.unwind r k) = some w) : Holds l w := by
  obtain ⟨q,h,pending⟩ := ok
  rcases r with ⟨e,t,i⟩
  cases pending with
  | done => contradiction
  | @block b k q saved =>
    cases Option.some.inj edge
    cases e with
    | normal => exact ⟨q,h,saved⟩
    | ret _ | jump _ _ => exact ⟨q,h,saved⟩
  | @restart body hd j n k inv q saved restore =>
    cases Option.some.inj edge
    have next := h.2
    cases e with
    | normal => exact ⟨q,restore t next,saved⟩
    | ret _ => exact ⟨q,next,saved⟩
    | jump b d =>
      cases d with
      | succ d => cases b <;> exact ⟨q,next,saved⟩
      | zero =>
        cases b with
        | true => exact ⟨q,next,saved⟩
        | false => exact ⟨q,restore t next,saved⟩

theorem preserve (link : Interface p) (ok : Holds l z)
    (edge : tick (machine p) o z = some w) : Holds l w := by
  cases z with
  | unwind r k => exact unwind ok edge
  | enter code k s i =>
    obtain ⟨q,proof,saved⟩ := ok
    cases code with
    | skip | jump _ _ =>
      cases Option.some.inj edge
      exact ⟨q,proof,saved⟩
    | stop j =>
      cases j with
      | none =>
        cases Option.some.inj edge
        exact ⟨q,proof.2,saved⟩
      | some j =>
        obtain ⟨a,read,_,_,last⟩ := proof
        have result : (machine p).result j s = some (.scalar a) := read
        simp only [tick,result,Option.map_some,Option.some.injEq] at edge
        cases edge
        exact ⟨q,last,saved⟩
    | seq a b =>
      cases Option.some.inj edge
      exact ⟨_,proof,Pending.block saved⟩
    | run ops =>
      obtain ⟨t,ran,next⟩ := live (ops := ops) (l := l) (r := q .normal) link proof (o i)
      simp only [tick,ran,Option.map_some,Option.some.injEq] at edge
      cases edge
      exact ⟨q,next,saved⟩
    | branch j a b =>
      obtain ⟨c,test,next⟩ := proof
      simp only [tick,test_eq (p := p) test,Option.map_some,Option.some.injEq] at edge
      cases edge
      cases c
      · exact ⟨q,by simpa using next,saved⟩
      · exact ⟨q,by simpa using next,saved⟩
    | loop h j body =>
      obtain ⟨inv,⟨n,entry⟩,observe,step⟩ := proof
      obtain ⟨t,ran,c,test,_,next⟩ := live link (step n s entry) (o i)
      cases c <;> simp only [tick,ran,bind,Option.bind_some,test_eq (p := p) test,
        Bool.false_eq_true,if_false,if_true,pure,Option.some.injEq] at edge next
      · cases edge
        exact ⟨q,next.2.2,saved⟩
      · cases edge
        refine ⟨_,next,Pending.restart saved ?_⟩
        rintro v ⟨m,_,valid⟩
        exact ⟨inv,⟨m,valid⟩,observe,step⟩

theorem reached (link : Interface p) (start : Holds l z)
    (path : Control.Path (tick (machine p) o) z w) : Holds l w := by
  induction path with
  | done => exact start
  | next edge _ ih => exact ih (preserve link start edge)

#print axioms preserve
#print axioms reached
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck
