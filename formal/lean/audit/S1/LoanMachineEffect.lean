import LoanMachineMemory

/-! Totality for a single paired step. Each pop contains the terminating
borrower execution, the actual restoration theorem and the original call
preparation. No suspended caller executes during that borrowed run. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint
open CoreVC.Native
set_option autoImplicit false
set_option maxHeartbeats 4000000

inductive Effect (d : Sequence.Env) (r : Route) : Machine.Label → Memory → Memory → Prop where
  | silent {m} : Effect d r .silent m m
  | push {i s j xs q f g stack} :
      q = r i j xs → d.lookup i = some f → d.lookup q.id = some g → Prepared d f g q s →
      Mixed.prepare s q = some (Mixed.caller s q,arguments q s) →
      Effect d r (.push j xs) ⟨⟨i,s⟩,stack⟩
        ⟨⟨q.id,arguments q s⟩,⟨i,Mixed.caller s q,q,(j,xs)⟩ :: stack⟩
  | pop {e : Entry.Event} {i s q f g stack u out t} :
      q = r i e.target e.args → d.lookup i = some f → d.lookup q.id = some g →
      Prepared d f g q s → Returns g.formals (arguments q s) u →
      Starts d.toWorld g u → Sequence.Conclusion d q.id g u → Sequence.Final d q.id g u out →
      (∃ a, Run (Sequence.program d) (((Sequence.program d).lookup q.id).body)
        (some u) (some out) (.ret .unit) a ∧ a) →
      Return q s out t → Effect d r (.pop e)
        ⟨⟨q.id,u⟩,⟨i,Mixed.caller s q,q,(e.target,e.args)⟩ :: stack⟩ ⟨⟨i,t⟩,stack⟩

variable {d : Sequence.Env} {r : Route} {allow : Nat → Prop} {root : Active}
  {ks js : List Key} {m : Memory} {p : Schema.Program} {l : Machine.Label}

theorem advance (all : Sequence.Entire d) (fit : Compatible p d r allow)
    (shape : balanced ks js l) (scalar : Machine.Valid p l) (before : Safe d r allow root ks m) :
    ∃ m', Safe d r allow root js m' ∧ Effect d r l m m' ∧
      ∀ o, Allowed o → act d r o m l = some m' := by
  cases l with
  | silent =>
    change ks = js at shape
    subst js
    exact ⟨m,before,.silent,fun _ _ => rfl⟩
  | push j xs =>
    change (j,xs) :: ks = js at shape
    subst js
    obtain ⟨⟨i,s⟩,stack⟩ := m
    obtain ⟨permitted,f,found,start⟩ := before.current
    obtain ⟨ok,g,target,accepted⟩ := fit i f permitted found s start j xs scalar
    have stage := prepare start accepted
    have built := stage.bound.bindings.1
    refine ⟨_,.child before rfl found target ok stage stage.ready (identity _ _),
      .push rfl found target stage built,?_⟩
    intro o _
    simp [act,built]
  | pop e =>
    change ks = (e.target,e.args) :: js at shape
    subst ks
    cases before with
    | @child _ i s stack _ _ q f g u parent chosen caller target _ stage start kept =>
      have conclusion := all.2.2 q.id g target u start
      obtain ⟨_,out,final,run,_,execute,_⟩ := conclusion
      obtain ⟨t,typed,ret,back⟩ := stage.resume (parent.start caller)
        final.typed (kept.trans final.returns)
      refine ⟨_,parent.advance caller typed ret,
        .pop chosen caller target stage kept start (all.2.2 _ _ target _ start) final run back,?_⟩
      intro o perm
      have replay := execute _ (Nat.lt_succ_self _) o.inner perm.1
      have resumed := back.orders _ (perm.2 q.loans)
      simp [act,guard,replay,resumed]

#print axioms advance
end Makoto.S1.Loans.Nested.Borrow.Joint
