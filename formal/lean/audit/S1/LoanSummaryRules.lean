import LoanLengthsCalls

/-! Call contracts for a graph of unit-returning procedures. At a call,
the caller checks its actual arguments and considers every reply that
satisfies the child's summary and the normal restoration relation.
No child body is executed by these conditions. -/
namespace Makoto.S1.Loans.Nested.Borrow.Summary
open Sequence Lengths Lengths.Calls
set_option autoImplicit false
set_option maxHeartbeats 7000000

abbrev Spec := Nat → Proc → Frame → Frame → Prop

def obligations (spec : Spec) (d : Env) (i : Nat) (f : Proc) (table : TableAt)
    (result : Frame → Prop) : Block → Frame → Prop
  | .done xs,s =>
    ∃ t, Calls.run d.types f table xs s = some t ∧ result t
  | .call xs _ plan rest,s =>
    ∃ saved child, Calls.run d.types f table xs s = some saved ∧
      d.lookup plan.id = some child ∧ acceptsCall d i f child plan saved = true ∧
      ∀ out resumed, spec plan.id child (arguments plan saved) out →
        Return plan saved out resumed → obligations spec d i f table result rest resumed

def Closed (spec : Spec) (d : Env) (tickets : Oracle) :=
  ∀ i f, d.lookup i = some f → ∀ s, Starts d.toWorld f s →
    obligations spec d i f (tickets i) (spec i f s) (d.code i) s

def Accurate (spec : Spec) (d : Env) :=
  ∀ i f, d.lookup i = some f → ∀ s, Starts d.toWorld f s →
    ∀ t, Final d i f s t → spec i f s t

variable {spec : Spec} {d : Env} {i : Nat} {f : Proc} {s t u : Frame}
  {block : Block} {tickets : Oracle} {p : Schema.Program}
  {table : TableAt} {σ : Scope} {result : Frame → Prop}

/-- Every finite derivation respects the contracts. This induction does
not assume a child summary, child termination, or prior correctness.
The recursive proof applies to the strictly smaller child derivation. -/
theorem respects (certified : Certified p d tickets) (closed : Closed spec d tickets)
    (path : Steps d i f block s t)
    (typed : Valid d.types f.slots s)
    (static : sites d.types f table σ block = true)
    (checked : obligations spec d i f table result block s) :
    Valid d.types f.slots t ∧ Returns f.formals s t ∧ result t := by
  induction path generalizing table σ result with
  | done ran =>
    obtain ⟨_,seen,goal⟩ := checked
    obtain ⟨actual,v,k⟩ := scanned typed (scannedAll typed static seen) _
    cases Option.some.inj (ran.symm.trans actual)
    exact ⟨v,k.returns,goal⟩
  | @call i f xs site plan rest child s saved out resumed t
      ran lookup _ _ entry _ reply _ childProof nextProof =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp static
    obtain ⟨_,_,seen,target,allowed,continueWith⟩ := checked
    obtain ⟨actual,v,k⟩ := scanned typed (scannedAll typed head seen) i
    cases Option.some.inj (ran.symm.trans actual)
    cases Option.some.inj (lookup.symm.trans target)
    obtain ⟨_,_,body⟩ := certified _ _ lookup
    obtain ⟨validChild,returns,summary⟩ :=
      childProof entry.valid body (closed _ _ lookup _ entry)
    obtain ⟨_,bindings,protect,forms,_⟩ := prepared v allowed
    obtain ⟨_,after,preserved,back⟩ :=
      respond bindings v protect validChild (returns.reindex forms)
    cases Option.some.inj ((reply.orders _ (.refl _)).symm.trans (back.orders _ (.refl _)))
    obtain ⟨valid,kept,ok⟩ := nextProof after tail (continueWith _ _ summary reply)
    exact ⟨valid,(k.returns.trans preserved).trans kept,ok⟩

theorem accurate (certified : Certified p d tickets) (closed : Closed spec d tickets) :
    Accurate spec d := by
  intro i f lookup s init t final
  obtain ⟨_,_,body⟩ := certified i f lookup
  exact (respects certified closed final.steps init.valid body
    (closed i f lookup s init)).2.2

/-- Uniqueness by comparison of finite derivations. -/
theorem deterministic (path : Steps d i f block s t)
    (another : Steps d i f block s u) : t = u := by
  induction path generalizing u with
  | done ran =>
    cases another with
    | done other => exact Option.some.inj (ran.symm.trans other)
  | call ran target _ _ _ _ reply _ childProof tailProof =>
    cases another with
    | call head lookup _ _ _ child back rest =>
      cases Option.some.inj (ran.symm.trans head)
      cases Option.some.inj (target.symm.trans lookup)
      cases childProof child
      cases Option.some.inj ((reply.orders _ (.refl _)).symm.trans (back.orders _ (.refl _)))
      exact tailProof rest

end Makoto.S1.Loans.Nested.Borrow.Summary
