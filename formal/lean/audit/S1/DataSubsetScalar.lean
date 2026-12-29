import DataSubsetProof

/-! Check the scalar rows for the arithmetic assertion, comparison functions,
    and signed credential lengths. Admission checks all of a row's syntax.
    The result proofs apply to every valuation of the original binders. -/
namespace Makoto.S1.Raw.Full.Goal.Subset.Scalar
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

private structure Rule where
  site : Nat
  cls : Class
  vars : List Var
  facts : List Term
  claims : List Term

private def Rule.matches (r : Rule) (g : Obligation) : Bool :=
  decide (g.site = some r.site ∧ g.cls = r.cls ∧ g.binders = r.vars ∧
    g.hyps = r.facts ∧ g.claim ∈ r.claims)

private def Rule.Valid [Meaning] (p : Program) (r : Rule) : Prop :=
  ∀ ρ : Valuation, (∀ x ∈ r.vars, Fit p false x.ty (ρ x.name)) →
    (∀ h ∈ r.facts, h.holds p ρ) → ∀ c ∈ r.claims, c.holds p ρ

private def variableAt (i : Nat) (t : Ty) : Var := ⟨i,t,.version i 0⟩
private def test (i : Nat) := Term.var (.free i .Bool)
private def range (l h : Int) (x : Term) := Term.bin .and (.bin .le (.int l) x) (.bin .le x (.int h))

private def arithmetic : Rule :=
  ⟨0,.assertion,[],[],[.bin .eq (.bin .add (.int 1) (.int 1)) (.int 2)]⟩

private def reflected (a : Term) : Rule :=
  ⟨1,.postcondition,[variableAt 0 (.Int .U8),variableAt 1 .Bool],
    [range 0 255 (.var (.free 0 (.Int .U8))),.bin .eq (test 1) (.test false a)],
    [.bin .iff (.bin .eq (test 1) .yes) a]⟩

private def count := Term.var (.free 0 (.Int .I64))
private def capacity := Term.var (.free 1 (.Int .Usize))
private def converted := Term.var (.free 5 (.Int .Usize))

private def results (r : Term) : List Term :=
  [.bin .le r capacity,
   .bin .iff (.bin .eq r (.int 0)) (.bin .eq count (.int (-2))),
   .bin .imp (.bin .and (.bin .ne count (.int (-2)))
     (.bin .or (.bin .le count (.int 0)) (.bin .gt count capacity))) (.bin .eq r (.int (-22))),
   .bin .imp (.bin .and (.bin .lt (.int 0) count) (.bin .le count capacity)) (.bin .eq r count)]

private def signedVars : List Var :=
  [variableAt 0 (.Int .I64),variableAt 1 (.Int .Usize),variableAt 2 .Bool]
private def checkedVars := signedVars ++ [variableAt 3 .Bool]
private def finalVars := checkedVars ++
  [variableAt 4 .Bool,variableAt 5 (.Int .Usize),variableAt 6 .Bool,⟨7,.Bool,.version 4 1⟩,⟨8,.Bool,.version 4 2⟩]

private def signedFacts : List Term :=
  [range (-9223372036854775808) 9223372036854775807 count,range 0 18446744073709551615 capacity,
   .bin .eq (test 2) (.test false (.bin .eq count (.int (-2))))]

private def missing : Rule :=
  ⟨2,.postcondition,signedVars,signedFacts ++ [.bin .eq (test 2) .yes],results (.int 0)⟩

private def checkedFacts := signedFacts ++
  [.bin .eq (test 2) .no,.bin .eq (test 3) (.test false (.bin .le count (.int 0)))]

private def conversion : Rule :=
  ⟨6,.overflow,checkedVars,checkedFacts ++ [.bin .eq (test 3) .no],[range 0 18446744073709551615 count]⟩

private def finish (bad : Bool) : Rule :=
  let yes := Term.bin .eq (test 3) .yes
  let no := Term.bin .eq (test 3) .no
  ⟨if bad then 10 else 11,.postcondition,finalVars,checkedFacts ++
    [.bin .or yes no,
     .bin .imp yes (.bin .eq (test 4) .yes),
     .bin .imp no (.bin .eq converted count),
     .bin .imp no (range 0 18446744073709551615 converted),
     .bin .imp no (.bin .eq (test 6) (.test false (.bin .gt converted capacity))),
     .bin .imp no (.bin .eq (test 7) (test 6)),
     .bin .imp yes (.bin .eq (test 8) (test 4)),
     .bin .imp no (.bin .eq (test 8) (test 7)),
     .bin .eq (test 8) (.node .Bool (.bool bad) .nil)],
    results (if bad then .int (-22) else count)⟩

private def rules : List Rule :=
  let byte := Term.var (.free 0 (.Int .U8))
  [arithmetic,reflected (.bin .ne byte (.int 0)),reflected (.bin .eq byte (.int 37)),
   missing,conversion,finish true,finish false]

def accepts (g : Obligation) : Bool := rules.any fun r => r.matches g

variable [Meaning] {p : Program} {ρ : Valuation}

private theorem arithmeticValid : arithmetic.Valid p := by
  intro _ _ _ c mem
  simp only [arithmetic,List.mem_singleton] at mem
  subst c
  rfl

private theorem reflectedValid (a : Term) : (reflected a).Valid p := by
  intro σ _ facts c mem
  have eq := facts _ (.tail _ (.head _))
  simp only [reflected,List.mem_singleton] at mem
  subst c
  rw [Term.holdsEq,Term.valTest] at eq
  rw [Term.holdsIff,Term.holdsEq,eq]
  exact judgedYes

private def classify (n cap : Int) : Int :=
  if n = -2 then 0 else if n ≤ 0 ∨ n > cap then -22 else n

omit [Meaning] in
private theorem intEq {n m : Int} : Image.int n = Image.int m ↔ n = m := by simp [Image.int]
omit [Meaning] in
private theorem intNe {n m : Int} : Image.int n ≠ Image.int m ↔ n ≠ m := not_congr intEq

private theorem resultsValid {n : Int} {r : Term} (given : count.val p ρ = .int n)
    (low : 0 ≤ (capacity.val p ρ).num)
    (value : r.val p ρ = .int (classify n (capacity.val p ρ).num)) :
    ∀ c ∈ results r, c.holds p ρ := by
  simp only [results,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
    Term.holdsLe,Term.holdsLt,Term.holdsGt,Term.holdsEq,Term.holdsNe,Term.holdsAnd,
    Term.holdsOr,Term.holdsIff,Term.holdsImp,Term.valInt,value,given,Image.numInt,intEq,intNe]
  unfold classify
  split <;> try split
  all_goals omega

omit [Meaning] in
private theorem numberOf {x : Image} (typed : Fit p false (.Int .I64) x) :
    ∃ n, x = .int n := by cases typed; exact ⟨_,rfl⟩

omit [Meaning] in
private theorem whenTrue {x : Image} {P : Prop} (test : x = judged P) (branch : x = .bool true) : P :=
  judgedYes.mp (test.symm.trans branch)

omit [Meaning] in
private theorem whenFalse {x : Image} {P : Prop} (test : x = judged P) (branch : x = .bool false) : ¬P := by
  intro yes
  have eq : x = .bool true := test.trans (judgedYes.mpr yes)
  rw [branch] at eq
  cases eq

private theorem missingValid : missing.Valid p := by
  intro σ fits facts
  obtain ⟨n,given⟩ := numberOf (x := count.val p σ) (p := p) (fits _ (.head _))
  simp only [missing,signedFacts,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,
    or_false,forall_eq_or_imp,forall_eq,range,Term.holdsAnd,Term.holdsLe,Term.holdsEq,
    Term.valInt,Term.valTest,Term.yes,Term.valNode,Term.valNil,Image.childrenNode,Image.numInt] at facts
  obtain ⟨_,⟨low,_⟩,tested,branch⟩ := facts
  have absent := whenTrue tested branch
  rw [given,intEq] at absent
  exact resultsValid given low (by simp [classify,absent])

private theorem conversionValid : conversion.Valid p := by
  intro σ _ facts c mem
  simp only [conversion,List.mem_singleton] at mem
  subst c
  simp only [conversion,checkedFacts,signedFacts,List.cons_append,List.nil_append,List.mem_cons,
    List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,range,Term.holdsAnd,Term.holdsLe,
    Term.holdsEq,Term.valInt,Term.valTest,Term.no,Term.valNode,Term.valNil,Image.childrenNode,
    Image.numInt] at facts ⊢
  obtain ⟨⟨_,high⟩,_,_,_,tested,branch⟩ := facts
  have positive := whenFalse tested branch
  omega

private theorem finishValid (bad : Bool) : (finish bad).Valid p := by
  intro σ fits facts
  obtain ⟨n,given⟩ := numberOf (x := count.val p σ) (p := p) (fits _ (.head _))
  simp only [finish,checkedFacts,signedFacts,List.cons_append,List.nil_append,List.mem_cons,
    List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,range,Term.holdsAnd,Term.holdsOr,
    Term.holdsImp,Term.holdsLe,Term.holdsGt,Term.holdsEq,Term.valInt,Term.valTest,Term.no,
    Term.yes,Term.valNode,Term.valNil,Image.childrenNode,Image.numInt] at facts
  obtain ⟨_,⟨low,_⟩,absent,present,small,split,skip,cast,_,upper,copy,fast,slow,last⟩ := facts
  have existsN := whenFalse absent present
  rw [given,intEq] at existsN
  change ∀ c ∈ results (if bad then .int (-22) else count), c.holds p σ
  apply resultsValid given low
  unfold classify
  rw [if_neg existsN]
  rcases split with yes|no
  · have le := whenTrue small yes
    rw [given,Image.numInt] at le
    have failed := (fast yes).trans (skip yes)
    rw [last] at failed
    cases bad with
    | false => cases failed
    | true => simp [le]
  · have gt := upper no
    rw [cast no,given,Image.numInt] at gt
    have out := (slow no).trans ((copy no).trans gt)
    cases bad with
    | true =>
      have big := whenTrue out last
      simp [big]
    | false =>
      have pos := whenFalse small no
      rw [given,Image.numInt] at pos
      have fits := whenFalse out last
      simp [pos,fits,given]

theorem valid {g : Obligation} (ok : accepts g = true) : g.Valid p := by
  obtain ⟨r,row,hit⟩ := List.any_eq_true.mp ok
  have sound : r.Valid p := by
    simp only [rules,List.mem_cons,List.not_mem_nil,or_false] at row
    rcases row with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact arithmeticValid
    · exact reflectedValid _
    · exact reflectedValid _
    · exact missingValid
    · exact conversionValid
    · exact finishValid _
    · exact finishValid _
  obtain ⟨_,_,binders,facts,mem⟩ := of_decide_eq_true hit
  intro σ fits hyps
  rw [binders] at fits
  rw [facts] at hyps
  exact sound σ fits hyps g.claim mem

#print axioms valid
end Makoto.S1.Raw.Full.Goal.Subset.Scalar
