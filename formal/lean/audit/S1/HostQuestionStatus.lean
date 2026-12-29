import HostQuestionFacts

/-! The first host clause describes the status, independent of whether
    a valid write window changed on failure. A count comes from operand
    three. A length comes from the final referent. -/
namespace Makoto.S1.Raw.Full.HostQuestions.Status
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 2000000

def failure (z : Term) : Term :=
  ((Term.int (-4095)).le z).and (z.le (.int (-1)))

def clause (kind : Host.Range) (clock : Bool) (ts : List Term) (out z : Term) :
    Option Term :=
  let ok := Term.bin .or (failure z)
  let nonneg := (Term.int 0).le z
  let bounded := fun (a b : Term) => (a.le z).and (z.le b)
  let isCode := fun (v : Int) => z.eq (.int v)
  match kind with
  | .any => some (.prop true)
  | .zero => some (ok (isCode 0))
  | .nonnegative => some (ok (if clock then .bin .ge z (.int 0) else nonneg))
  | .positive => some (ok (.bin .ge z (.int 1)))
  | .length => some (ok (bounded (.int 0) (.len out)))
  | .port => some (ok (bounded (.int 1) (.int 65535)))
  | .alpn => some (ok ((bounded (.int 0) (.int 255)).and (z.le (.len out))))
  | .der => some (ok (bounded (.int 1) (.len out)))
  | .count => do return ok (bounded (.int 0) (← ts[3]?))
  | .verify => some (ok (.bin .or (isCode 0) (isCode 1)))
  | .signal => some (ok (.bin .or (.bin .or (isCode 2) (isCode 3)) (isCode 15)))
  | .fixed n => some (ok (isCode n))
  | .seal | .decrypt => none

def expected (op : HostOp) :=
  clause (Host.shape (HostDispatch.record op)).status (op == .SteadyMs || op == .SteadyNs)

-- Both steady clock contracts spell the success test as result >= 0.
example (z : Term) : expected .SteadyNs [] (.int 0) z =
    some (.bin .or (failure z) (.bin .ge z (.int 0))) := rfl

variable [Meaning] {p : Schema.Program} {ρ : Valuation} {kind : Host.Range}
    {clock : Bool} {ts : List Term} {out result t : Term} {z : Int} {len n : Nat}

def usesLength : Host.Range → Bool
  | .length | .der | .alpn => true
  | _ => false

theorem exactRange (got : clause kind clock ts out result = some t)
    (code : result.val p ρ = .int z)
    (size : usesLength kind → (out.val p ρ).children.length = len)
    (count : kind = .count → ∀ v : Term, ts[3]? = some v → (v.val p ρ).num = n) :
    t.holds p ρ ↔ (-4095 ≤ z ∧ z ≤ -1) ∨ Host.success len n z kind := by
  cases kind <;> simp only [clause,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at got
  all_goals try contradiction
  all_goals try obtain ⟨v,hv,rfl⟩ := got
  all_goals try subst t
  all_goals try specialize size rfl
  all_goals try specialize count rfl _ hv
  all_goals cases clock <;>
    simp [failure,Host.success, *,and_assoc,or_assoc]

theorem sound {op : HostOp} {X : Type} {c : Host.Call X} {obs : Host.Observe X}
    {xs ys fresh : List Int} (accepted : expected op ts out result = some t)
    (which : c.op = HostDispatch.record op)
    (facts : HostBuffers.Facts obs c xs ys fresh z)
    (code : result.val p ρ = .int z)
    (size : usesLength (Host.shape c.op).status → out.val p ρ = bytes ys)
    (count : (Host.shape c.op).status = .count →
      ∀ v : Term, ts[3]? = some v → (v.val p ρ).num = c.n) :
    t.holds p ρ := by
  unfold expected at accepted
  rw [← which] at accepted
  apply (exactRange (len := xs.length) accepted code _ count).mpr facts.range
  intro use
  simp [size use,bytes,show ys.length = xs.length from Int.ofNat_inj.mp facts.sameLength]

#print axioms sound
#print axioms exactRange
end Makoto.S1.Raw.Full.HostQuestions.Status
