import DataErasedCompoundRows

/-! A direct proof route for caller and declaration rows. In addition
    to the ordinary rules, discharge a disjunction from either hypothesis
    and verify a drop between conditional integer ranks from the pre-
    and post-state facts. The bounds are checked at each back edge. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5200000

def disjunction (g : Obligation) :=
  match g.claim with
  | .bin .or a b => decide (a ∈ g.hyps ∨ b ∈ g.hyps)
  | _ => false

def denied (hs : List Term) (c : Term) :=
  decide (c.not ∈ hs) || match c with
  | .bin .eq a b => decide (b = .yes ∧ a.eq .no ∈ hs)
  | _ => false

def falling (g : Obligation) :=
  match g.claim with
  | .bin .and pre (.bin .lt (.ite next _ (.int low)) (.ite now (.int high) other)) =>
    decide (pre = Term.le (.int 0) (.ite now (.int high) other) ∧ now ∈ g.hyps ∧
      0 ≤ high ∧ low < high) && denied g.hyps next
  | _ => false

def admits (g : Obligation) := Universal.admits g || disjunction g || falling g

def declarations (p : Program) :=
  p.lemmas.zipIdx.all fun (_,j) => (LemmaQuestions.goals p j).any (·.all admits)

def verifyUsing (guess : Program → Rows → MapAt) (bs : List UInt8) (level dep : Nat → Nat)
    (fuel n : Nat) : Option (Program × Rows) := do
  let (p,rows) ← Quantified.inspectAt bs level dep fuel
  guard (declarations p)
  guard ((SourceProof.regular rows).all fun item => item.2.all admits)
  guard (discharged p n (guess p rows) rows)
  return (p,rows)

def verify (bs : List UInt8) (level dep : Nat → Nat) (fuel n : Nat)
    (hint : MapAt) : Option (Program × Rows) := verifyUsing (fun _ _ => hint) bs level dep fuel n

variable {p : Program} {g : Obligation} {hs : List Term} {test : Term} {ρ : Valuation}
    {bs : List UInt8} {level dep : Nat → Nat} {n fuel : Nat} {hint : MapAt} {rows : Rows}

theorem disjunct [Meaning] (ok : disjunction g = true) : g.Valid p := by
  intro ρ _ facts
  unfold disjunction at ok
  split at ok <;> try contradiction
  rename_i a b eq
  rw [eq,Term.holdsOr]
  exact (of_decide_eq_true ok).imp (facts a) (facts b)

theorem negative [Meaning] (ok : denied hs test = true) (facts : Transfer.Facts p ρ hs) :
    ¬ test.holds p ρ := by
  simp only [denied,Bool.or_eq_true,decide_eq_true_eq] at ok
  rcases ok with known|eq
  · exact Term.holdsNot.mp (facts _ known)
  split at eq <;> try contradiction
  rename_i a b same
  obtain ⟨rfl,mem⟩ := of_decide_eq_true eq
  have no := Term.holdsEq.mp (facts _ mem)
  rw [Term.holdsEq,no]
  simp

theorem decreases [Meaning] (ok : falling g = true) : g.Valid p := by
  intro ρ _ facts
  unfold falling at ok
  split at ok <;> try contradiction
  rename_i pre next unused low now high other eq
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨rfl,here,pos,lt⟩,later⟩ := ok
  have yes := facts now here
  have no := negative (p := p) (ρ := ρ) later facts
  rw [eq,Term.holdsAnd,Term.holdsLe,Term.holdsLt]
  simpa only [Term.valIte,if_pos yes,if_neg no,Term.valInt,Image.numInt] using And.intro pos lt

theorem valid [Meaning] (ok : admits g = true) : g.Valid p := by
  simp only [admits,Bool.or_eq_true] at ok
  rcases ok with (a|b)|c
  · exact Universal.valid a
  · exact disjunct b
  exact decreases c

theorem declared [Meaning] (ok : declarations p = true) : SourceProof.Proved p := by
  intro i l index
  have hit := List.all_eq_true.mp ok (l,i) (List.mem_zipIdx_iff_getElem?.mpr index)
  simp only [Option.any_eq_true] at hit
  obtain ⟨gs,made,done⟩ := hit
  exact ⟨gs,made,fun _ mem => valid (List.all_eq_true.mp done _ mem)⟩

theorem verifiedUsing {guess : Program → Rows → MapAt}
    (ok : verifyUsing guess bs level dep fuel n = some (p,rows)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧
    (∀ m, @SourceProof.Proved m p ∧ @All m p rows) ∧
    Quantified.AllGoals p fuel ∧ Ranked.Correct p := by
  simp only [verifyUsing,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨⟨p,rows⟩,made,_,decl,_,ordinary,_,calls,rfl,rfl⟩ := ok
  have regular : ∀ m, @All m p (SourceProof.regular rows) :=
    fun _ _ mem _ hit => valid (List.all_eq_true.mp (List.all_eq_true.mp ordinary _ mem) _ hit)
  obtain ⟨read,goals,correct⟩ := packageChecked made (fun _ => declared decl)
    (fun _ => regular _) calls
  exact ⟨read,fun m => ⟨declared decl,discharge (declared decl) calls (regular m)⟩,goals,correct⟩

theorem verified (ok : verify bs level dep fuel n hint = some (p,rows)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧
    (∀ m, @SourceProof.Proved m p ∧ @All m p rows) ∧
    Quantified.AllGoals p fuel ∧ Ranked.Correct p :=
  verifiedUsing (guess := fun _ _ => hint) ok

#print axioms verifiedUsing
#print axioms disjunct
#print axioms negative
#print axioms decreases
#print axioms valid
#print axioms declared
#print axioms verified
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound
