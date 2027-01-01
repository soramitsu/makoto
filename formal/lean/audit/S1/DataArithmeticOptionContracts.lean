import DataArithmeticRegionMethod

/-! Open both arms of an option contract from the original selector type.
    The tag, optional binder, fallback and repeated selector must all match. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Optional
open Schema Raw.Full
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Calls.Series.Control
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

section
structure Arms where
  ty : Schema.Ty
  id : Nat
  test : Term
  yes : Term
  no : Term

def Arms.text (w : Arms) :=
  Term.pick (.Option w.ty) (some 1) (some w.id) w.test w.yes
    (.pick (.Option w.ty) (some 0) none w.test w.no (.prop false))

def parse : Term → Option Arms
  | .pick (.Option ty) _ (some i) test yes (.pick _ _ _ _ no _) => some ⟨ty,i,test,yes,no⟩
  | _ => none

def typed (vs : List Var) (w : Arms) : Bool :=
  vs.any fun v => decide (w.test = Term.var v.name ∧ v.ty = Schema.Ty.Option w.ty)

def Branch [Meaning] (p : Schema.Program) (ρ : Valuation) (w : Arms) :=
  (w.test.val p ρ = .node .none [] ∧ w.no.holds p ρ) ∨
  ∃ d, Fit p false w.ty d ∧ w.test.val p ρ = .node .some [d] ∧ w.yes.holds p (ρ.with (.bound w.id) d)

variable {p : Schema.Program} [m : Meaning] {ρ : Valuation} {vs : List Var} {w : Arms}

theorem openArms (fits : Receipts.Fields.Appropriate p ρ vs)
    (type : typed vs w = true) (claim : w.text.holds p ρ) : Branch p ρ w := by
  obtain ⟨v,member,ok⟩ := List.any_eq_true.mp type
  obtain ⟨test,kind⟩ := of_decide_eq_true ok
  have fit : Fit p false (.Option w.ty) (w.test.val p ρ) := by
    rw [test,← kind]
    exact fits v member
  generalize selected : w.test.val p ρ = d at fit
  cases fit with
  | none =>
    left
    refine ⟨selected,?_⟩
    rw [Arms.text,Term.holdsPick,selected,if_neg (by exact Bool.false_ne_true),
      Term.holdsPick,selected,if_pos (by rfl)] at claim
    exact claim
  | @some _ x inner =>
    right
    refine ⟨x,inner,selected,?_⟩
    simpa [Arms.text,Term.holdsPick,selected,tagged,Valuation.opened,Goal.inside,chosen] using claim
end

/-! Recover a deterministic answer only when the generated branch
    predicates exclude all other outcomes. Proofs from concrete terms hold
    at every valuation, including the valuation inside a payload arm. -/
section
def output : Option Int → Image
  | none => .node .none []
  | some n => .node .some [.int n]

abbrev Consequence (p : Schema.Program) (w : Arms) :=
  {r : Option Int // ∀ [m : Meaning] (ρ : Valuation), Follows p m →
    Branch p ρ w → w.test.val p ρ = output r}

def deterministic (p : Schema.Program) (fuel : Nat) (w : Arms) : Option (Consequence p w) :=
  match shape : w.yes with
  | .bin .and condition (.bin .eq (.var (.bound i)) rhs) => do
    let ⟨b,known⟩ ← ClosedTerms.truth p fuel (fun _ => none) condition
    if yes : b = true then
      let ⟨c,other⟩ ← ClosedTerms.truth p fuel (fun _ => none) w.no
      if enough : i = w.id ∧ c = false then
        let ⟨.node (.int n) [],right⟩ ← ClosedTerms.value p fuel (fun _ => none) rhs | none
        return ⟨some n,by
          intro _ ρ facts branch
          rcases branch with ⟨_,no⟩ | ⟨d,_,found,ok⟩
          · have hit := (other ρ facts (by intro _ _ h; contradiction)).mp no
            rw [enough.2] at hit
            contradiction
          rw [shape,Term.holdsAnd,Term.holdsEq,Term.valVar,enough.1,
            right _ facts (by intro _ _ h; contradiction)] at ok
          have same : d = Image.int n := by simpa [Valuation.with] using ok.2
          rw [found,same]
          rfl⟩
      else none
    else
      return ⟨none,by
        intro _ ρ facts branch
        rcases branch with ⟨found,_⟩ | ⟨d,_,_,ok⟩
        · exact found
        rw [shape,Term.holdsAnd] at ok
        exact False.elim (yes ((known _ facts (by intro _ _ h; contradiction)).mp ok.1))⟩
  | _ => none

abbrev Known (p : Schema.Program) (g : Obligation) (a : Term) :=
  {r : Option Int // ∀ [m : Meaning] (ρ : Valuation), Follows p m →
    Receipts.Fields.Appropriate p ρ g.binders →
    Receipts.Agreement.TrueAt p ρ g.hyps → a.val p ρ = output r}

def recover (p : Schema.Program) (fuel n : Nat) (g : Obligation) (a : Term)
    (h : {u // u ∈ g.hyps}) : Option (Known p g a) := do
  let w ← parse h.val
  if valid : Expansion.resolve g.hyps n a = w.test ∧ h.val = w.text ∧ typed g.binders w then
    let ⟨r,answer⟩ ← deterministic p fuel w
    return ⟨r,by
      intro _ ρ facts fits hs
      obtain ⟨eq,original,kind⟩ := valid
      rw [← Expansion.resolved hs n a,eq]
      apply answer ρ facts
      apply openArms fits kind
      rw [← original]
      exact hs _ h.property⟩
  else none

def read (p : Schema.Program) (fuel n : Nat) (g : Obligation) :
    (a : Term) → Option (Known p g a)
  | .node _ .none .nil => some ⟨none,by intro _ ρ _ _ _; rfl⟩
  | .node _ .some (.cons (.int v) .nil) => some ⟨some v,by intro _ ρ _ _ _; rfl⟩
  | a => g.hyps.attach.findSome? (recover p fuel n g a)

theorem injective {x y : Option Int} : output x = output y ↔ x = y := by
  cases x <;> cases y <;> simp [output,Image.int]
end

/-! Resolve names from the outer context under one binder. Refuse any
    substitution whose replacement mentions the opened binder. -/
section
def alias (hs : List Term) (i : Nat) (a : Term) : Term :=
  let b := Receipts.Limits.lookupValue a hs
  if b.skips i then b else a

def lower (hs : List Term) (i : Nat) : Term → Term
  | .var (.free k ty) => alias hs i (.var (.free k ty))
  | .get ty x y => .get ty (lower hs i x) (lower hs i y)
  | .len a => .len (lower hs i a)
  | .bin op a b => .bin op (lower hs i a) (lower hs i b)
  | .cons a b => .cons (lower hs i a) (lower hs i b)
  | .app k args => .app k (lower hs i args)
  | a => a

def under (hs : List Term) (i : Nat) : Term → Term
  | .bin .and a b => .bin .and (under hs i a) (under hs i b)
  | .bin .or a b => .bin .or (under hs i a) (under hs i b)
  | .bin .imp a b => .bin .imp (under hs i a) (under hs i b)
  | .bin .iff a b => .bin .iff (under hs i a) (under hs i b)
  | .not a => .not (under hs i a)
  | .bin op a b => .bin op (lower hs i a) (lower hs i b)
  | .app j args => .app j (lower hs i args)
  | a => a

def failedArm (hs : List Term) : Term → Term
  | .all i ty a => .all i ty (under hs i a)
  | a => Receipts.Agreement.formula hs a

variable {p : Schema.Program} [Meaning] {ρ : Valuation} {hs : List Term}

theorem free (facts : Receipts.Agreement.TrueAt p ρ hs)
    (i k : Nat) (ty : Schema.Ty) (d : Image) :
    (alias hs i (.var (.free k ty))).val p (ρ.with (.bound i) d) =
    (Term.var (.free k ty)).val p (ρ.with (.bound i) d) := by
  unfold alias
  dsimp only
  split
  · rename_i good
    rw [Term.apartVal good (by simp),Receipts.Limits.found facts]
    simp [Valuation.with]
  rfl

theorem lowered (facts : Receipts.Agreement.TrueAt p ρ hs) (i : Nat) (d : Image) (a : Term) :
    (lower hs i a).val p (ρ.with (.bound i) d) = a.val p (ρ.with (.bound i) d) := by
  induction a <;> try rfl
  case var x => cases x <;> first | rfl | exact free facts _ _ _ _
  all_goals simp [lower,Term.valApp, *]

theorem beneath (facts : Receipts.Agreement.TrueAt p ρ hs) (i : Nat) (d : Image) (a : Term) :
    (under hs i a).holds p (ρ.with (.bound i) d) ↔ a.holds p (ρ.with (.bound i) d) := by
  induction a <;> try rfl
  case not a ih => simp [under,ih]
  case bin op a b ih jh =>
    cases op <;> simp [under,lowered facts,ih,jh] <;> rfl
  case app => simp [under,Term.holdsApp,lowered facts]

theorem fallback (facts : Receipts.Agreement.TrueAt p ρ hs) (a : Term) :
    (failedArm hs a).holds p ρ ↔ a.holds p ρ := by
  unfold failedArm
  split
  · simp only [Term.holdsAll,beneath facts]
  exact Receipts.Agreement.sameTruth facts _
end

#print axioms deterministic
#print axioms recover
#print axioms read

#print axioms openArms
#print axioms injective
#print axioms free
#print axioms lowered
#print axioms beneath
#print axioms fallback
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Optional
