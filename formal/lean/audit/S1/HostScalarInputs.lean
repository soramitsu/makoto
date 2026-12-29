import HostQuestionSound
import DataGoalCall
import HostRequestProof
import HostArgList
import HostStep

/-! Relate generated host argument terms to the actual scalar operands.
    The count bound for a successful write or send is operand three.
    Its value comes from the incoming store, before status writeback. -/
namespace Makoto.S1.Raw.Full.HostQuestions
open Schema Goal HostLive
set_option autoImplicit false
set_option maxHeartbeats 3000000

variable {p : Schema.Program} {f g : Func} {s : Store} {σ : Sym} {ρ : Valuation}
  {a : HostLive.Site} {args : List Arg} {ts : List Term} {v : Term} {n i : Nat}
  {z : Int} {ty : IntTy}

theorem inputAt {k : Nat} {qs : List Param} {arg : Arg}
    (read : inputs p f σ g k qs args = some ts)
    (here : args[i]? = some arg) (atTerm : ts[i]? = some v) :
    ∃ mode, pass p f σ g (k+i) mode arg = some v := by
  induction qs generalizing i k args ts with
  | nil =>
    cases args <;> simp [inputs] at read here
  | cons q qs ih =>
    cases args with
    | nil => simp at here
    | cons x xs =>
      simp only [inputs,Option.bind_eq_bind,Option.bind_eq_some_iff,
        Option.pure_def,Option.some.injEq] at read
      obtain ⟨t,first,us,next,rfl⟩ := read
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at here atTerm
        subst arg v
        exact ⟨q.mode,first⟩
      | succ j =>
        rw [show k + j.succ = k + 1 + j by omega]
        exact ih next here atTerm

theorem scalarOperand
    (ready : HostLive.Ready p f s (.Call (some a.dst) (.Fn a.callee) args [])
      (HostLive.readArg p f s) a)
    (read : inputs p f σ g 0 g.params args = some ts)
    (actual : a.actuals[i]? = some (.scalar ty z)) (atTerm : ts[i]? = some v) :
    ∃ o, Goal.operand σ o = some v ∧ readOperand s o = some (number z ty,s) := by
  obtain ⟨xs,arg,call,here,origin⟩ := ready.position actual
  cases call
  obtain ⟨_,o,rfl,got,_⟩ := origin
  obtain ⟨mode,passed⟩ := inputAt read here atTerm
  cases mode <;> simp only [pass,Goal.passes,Option.bind_eq_bind,
    Option.bind_eq_some_iff,reduceCtorEq] at passed
  obtain ⟨_,_,known⟩ := passed
  exact ⟨o,known,got⟩

theorem scalarValue [Meaning] (sim : Goal.Sim p f ρ σ.cur s)
    (ready : HostLive.Ready p f s (.Call (some a.dst) (.Fn a.callee) args [])
      (HostLive.readArg p f s) a)
    (read : inputs p f σ g 0 g.params args = some ts)
    (actual : a.actuals[i]? = some (.scalar ty z)) (atTerm : ts[i]? = some v) :
    v.val p ρ = .int z := by
  obtain ⟨o,known,got⟩ := scalarOperand ready read actual atTerm
  exact seesNumber (readSees sim known Below.refl got).1

theorem countSlot
    (ready : HostLive.Ready p f s (.Call (some a.dst) (.Fn a.callee) args [])
      (HostLive.readArg p f s) a)
    (count : (Host.shape a.call.op).status = .count) :
    a.actuals[3]? = some (.scalar .Usize a.call.n) := by
  have idx : countIndex a.op = some 3 := by
    change (Host.shape (HostDispatch.record a.op)).status = .count at count
    generalize a.op = op at count ⊢
    cases op <;> first | rfl | contradiction
  obtain ⟨z,slot,num⟩ := countActual ready.layout idx
  have fits := ready.scalarValid slot
  have nonneg : 0 ≤ z := by
    simp [Raw.Data.inRange,Raw.Data.bits,Raw.Data.signed] at fits
    omega
  change a.call.n = z.toNat at num
  rw [num,Int.toNat_of_nonneg nonneg]
  exact slot

theorem scalarCount [Meaning] (sim : Goal.Sim p f ρ σ.cur s)
    (ready : HostLive.Ready p f s (.Call (some a.dst) (.Fn a.callee) args [])
      (HostLive.readArg p f s) a)
    (read : inputs p f σ g 0 g.params args = some ts)
    (count : (Host.shape a.call.op).status = .count) :
    ∀ v : Term, ts[3]? = some v → (v.val p ρ).num = a.call.n := by
  intro v found
  rw [scalarValue sim ready read (countSlot ready count) found,Image.numInt]

theorem scalarLow [Meaning] (old : σ.low n = true)
    (ready : HostLive.Ready p f s (.Call (some a.dst) (.Fn a.callee) args [])
      (HostLive.readArg p f s) a)
    (read : inputs p f σ g 0 g.params args = some ts)
    (count : (Host.shape a.call.op).status = .count) :
    ∀ v : Term, ts[3]? = some v → v.low n = true := by
  intro v found
  obtain ⟨_,known,_⟩ := scalarOperand ready read (countSlot ready count) found
  exact operandLow old known

#print axioms scalarCount
#print axioms scalarLow
end Makoto.S1.Raw.Full.HostQuestions
