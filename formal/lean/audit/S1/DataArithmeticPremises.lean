import DataArithmeticOptionMethod
import HostMixedReceiptInstances

/-! An empty integer interval excludes its guarded branch at every value.
    The endpoints must not depend on the binder being opened. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Premises
open Schema Raw.Full
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Calls.Series.Control
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

section
open Carriers.Live

def empty (s : Method) (p : Schema.Program) (g : Obligation) : Term → Bool
  | .all id _ (.bin .imp (.bin .and (.bin .le lo (.var (.bound i)))
      (.bin .lt (.var (.bound j)) hi)) _) =>
    decide (id = i ∧ id = j) && lo.skips id && hi.skips id && Regions.ask s p g (hi.le lo)
  | _ => false

variable {p : Schema.Program} [m : Meaning] {ρ : Valuation}
    {s : Method} {g : Obligation} {a : Term}

theorem vacuous (facts : Follows p m) (fits : Receipts.Fields.Appropriate p ρ g.binders)
    (hs : Receipts.Agreement.TrueAt p ρ g.hyps)
    (ok : empty s p g a = true) : a.holds p ρ := by
  unfold empty at ok
  split at ok <;> try contradiction
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨rfl,rfl⟩,lower⟩,upper⟩,proved⟩ := ok
  have le := Term.holdsLe.mp (Regions.asked facts fits hs proved)
  rw [Term.holdsAll]
  intro d _
  rw [Term.holdsImp,Term.holdsAnd,Term.holdsLe,Term.holdsLt,
    Term.apartVal lower (by simp),Term.apartVal upper (by simp)]
  intro range
  omega
end

/-! Preserve a guarded invariant when the upper bound advances by at
    most one. The new index is checked with capture-free substitution and
    all lower indices still need the original universal assumption. -/
section
open Carriers.Live

def instanced (s : Method) (p : Schema.Program) (g : Obligation) :=
  let h := Receipts.Indexed.prep p g
  decide (h.hyps.length ≠ g.hyps.length ∨ h.claim ≠ g.claim) && s.solve p (.obligation h)

def denied (hs : List Term) : Term → Bool
  | .bin .ne a b => hs.any fun h => match h with
    | .bin .eq x (.test _ (.bin .eq y z)) =>
      decide (x.eq Term.no ∈ hs ∧ Expansion.resolve hs 8 y = Expansion.resolve hs 8 a ∧
        Expansion.resolve hs 8 z = Expansion.resolve hs 8 b)
    | _ => false
  | _ => false

def endpoint (s : Method) (p : Schema.Program) (g : Obligation) (t : Term) :=
  Regions.ask s p g t || denied g.hyps t || instanced s p {g with claim := t}

def universal (i : Nat) (lo hi body : Term) : Term :=
  let x := Term.var (.bound i)
  .all i .MathInt (((lo.le x).and (x.lt hi)).imp body)

def advance (s : Method) (p : Schema.Program) (g : Obligation) (i : Nat)
    (lo hi body : Term) (h : Term) :=
  match h with
  | .all _ _ (.bin .imp (.bin .and _ (.bin .lt _ old)) _) =>
    decide (h = universal i lo old body) && old.skips i &&
    Receipts.Indexed.valueIndex old && Receipts.Choice.integer p g.binders old &&
    Regions.ask s p g (hi.eq (.bin .add old (.int 1))) &&
    (Receipts.Indexed.bind i old body).any (endpoint s p g)
  | _ => false

def stepCheck (s : Method) (p : Schema.Program) (g : Obligation) : Term → Bool
  | .all i .MathInt (.bin .imp (.bin .and (.bin .le lo (.var (.bound j)))
      (.bin .lt (.var (.bound k)) hi)) body) =>
    decide (i = j ∧ i = k) && hi.skips i && g.hyps.any (advance s p g i lo hi body)
  | _ => false

variable {p : Schema.Program} [m : Meaning] {ρ : Valuation}
    {s : Method} {g : Obligation} {a : Term}

theorem different (hs : Receipts.Agreement.TrueAt p ρ g.hyps)
    (ok : denied g.hyps a = true) : a.holds p ρ := by
  unfold denied at ok
  split at ok <;> try contradiction
  rename_i l r
  obtain ⟨h,mem,pass⟩ := List.any_eq_true.mp ok
  have known := hs h mem
  split at pass <;> try contradiction
  rename_i x k y z _
  obtain ⟨falseAt,left,right⟩ := of_decide_eq_true pass
  rw [Term.holdsNe,← Expansion.resolved hs 8 l,← Expansion.resolved hs 8 r,← left,← right,
    Expansion.resolved hs,Expansion.resolved hs]
  intro eq
  have off := Term.holdsEq.mp (hs _ falseAt)
  rw [Term.holdsEq,Term.valTest,off] at known
  simp [Term.no,judged,eq,Image.bool] at known

theorem atEndpoint (facts : Follows p m) (fits : Receipts.Fields.Appropriate p ρ g.binders)
    (hs : Receipts.Agreement.TrueAt p ρ g.hyps)
    (ok : endpoint s p g a = true) : a.holds p ρ := by
  rcases Bool.or_eq_true_iff.mp ok with direct | final
  · rcases Bool.or_eq_true_iff.mp direct with check | ne
    · exact Regions.asked facts fits hs check
    exact different hs ne
  let h := {g with claim := a}
  have proved : Obligation.Valid p (Receipts.Indexed.prep p h) :=
    s.sound (c := .obligation (Receipts.Indexed.prep p h)) facts (Bool.and_eq_true_iff.mp final).2
  exact Receipts.Indexed.prepared proved ρ fits hs

theorem advanced (facts : Follows p m) (fits : Receipts.Fields.Appropriate p ρ g.binders)
    (hs : Receipts.Agreement.TrueAt p ρ g.hyps)
    (ok : stepCheck s p g a = true) : a.holds p ρ := by
  unfold stepCheck at ok
  split at ok <;> try contradiction
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true] at ok
  obtain ⟨⟨⟨rfl,rfl⟩,hiFree⟩,h,mem,pass⟩ := ok
  have prior := hs _ mem
  unfold advance at pass
  split at pass <;> try contradiction
  simp only [Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true] at pass
  obtain ⟨⟨⟨⟨⟨same,oldFree⟩,value⟩,integer⟩,limit⟩,t,made,hit⟩ := pass
  rw [same,universal,Term.holdsAll] at prior
  have bound := congrArg Image.num (Term.holdsEq.mp (Regions.asked facts fits hs limit))
  simp only [Term.valBin,Term.valInt,Image.numInt,numeric] at bound
  rw [Term.holdsAll]
  intro d kind
  cases kind with
  | @math z =>
    rw [Term.holdsImp,Term.holdsAnd,Term.holdsLt,Term.apartVal hiFree (by simp)]
    intro range
    have low := prior (.int z) .math
    rw [Term.holdsImp,Term.holdsAnd,Term.holdsLt,Term.apartVal oldFree (by simp)] at low
    have scalar := Receipts.Choice.typed fits integer
    have atEnd := atEndpoint facts fits hs hit
    unfold Term.holds at atEnd
    rw [Receipts.Indexed.replaced made (ρ := ρ) (fun _ _ _ => rfl)
      (Receipts.Indexed.valued value)] at atEnd
    generalize eq : Term.val p _ ρ = d at scalar
    cases scalar with
    | @math y =>
      rw [eq] at low bound atEnd
      simp only [Term.valVar,Valuation.with,if_true,Image.numInt] at low bound range
      by_cases earlier : z < y
      · exact low ⟨range.1,earlier⟩
      have sameIndex : z = y := by omega
      subst z
      exact atEnd
end

/-! Keep original hypotheses. Append a rendered definition only when the
    call was known as a proposition. Select a value arm only after verifying
    its controlling predicate in the original context. -/
section
open Carriers.Live

def consequence (p : Schema.Program) : Term → List Term
  | .app i args => (expand p true i args).toList
  | _ => []

def enlarged (p : Schema.Program) (g : Obligation) : Obligation :=
  {g with hyps := g.hyps ++ g.hyps.flatMap (consequence p)}

def choose (s : Method) (p : Schema.Program) (g : Obligation) (a : Term) :=
  let next := Expansion.normalize p a
  match next with
  | .ite cond x y =>
    if Regions.ask s p g cond then x
    else if Regions.ask s p g (.not cond) then y else next
  | _ => next

def reduced (s : Method) (p : Schema.Program) (g : Obligation) : Term → Term
  | .bin .eq a b => (choose s p g a).eq (choose s p g b)
  | .bin .ne a b => .bin .ne (choose s p g a) (choose s p g b)
  | t => t

variable {p : Schema.Program} [m : Meaning] {ρ : Valuation} {g : Obligation} {s : Method}

theorem augmented (facts : Follows p m) (hs : Receipts.Agreement.TrueAt p ρ g.hyps) :
    Receipts.Agreement.TrueAt p ρ (enlarged p g).hyps := by
  intro h mem
  rcases List.mem_append.mp mem with old | fresh
  · exact hs _ old
  obtain ⟨u,hit,found⟩ := List.mem_flatMap.mp fresh
  unfold consequence at found
  split at found <;> try contradiction
  exact (asPredicate facts ρ (Option.mem_toList.mp found)).mp (hs _ hit)

theorem chosen (facts : Follows p m) (fits : Receipts.Fields.Appropriate p ρ g.binders)
    (hs : Receipts.Agreement.TrueAt p ρ g.hyps) (a : Term) :
    (choose s p g a).val p ρ = a.val p ρ := by
  conv => rhs; rw [← Expansion.normalized facts a]
  unfold choose
  dsimp only
  split
  · split
    · rename_i form yes
      rw [form,Term.valIte,if_pos (Regions.asked facts fits hs yes)]
    split
    · rename_i form _ no
      rw [form,Term.valIte,if_neg (Term.holdsNot.mp (Regions.asked facts fits hs no))]
    rfl
  rfl

theorem same (facts : Follows p m) (fits : Receipts.Fields.Appropriate p ρ g.binders)
    (hs : Receipts.Agreement.TrueAt p ρ g.hyps) (a : Term) :
    (reduced s p g a).holds p ρ ↔ a.holds p ρ := by
  unfold reduced
  split
  · simp only [Term.holdsEq,chosen facts fits hs]
  · simp only [Term.holdsNe,chosen facts fits hs]
  rfl
end

#print axioms vacuous
#print axioms different
#print axioms atEndpoint
#print axioms advanced
#print axioms augmented
#print axioms chosen
#print axioms same
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Premises
