import EchoPortLiteral
import EchoRowsChecked
import DataSubsetCert

/-! Validate the two callers together with the parser they invoke in
    the same decoded program. A leaf must follow from a typed result,
    its full call postcondition and both generated copy equalities. -/
namespace Makoto.S1.Raw.Full.Goal.EchoPortLiteral
open Schema EchoRows
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

def readParts : Term → Option (List Int)
  | .nil => some []
  | .cons (.int x) xs => (readParts xs).map (x :: ·)
  | _ => none

/-- Only a search hint. A prefix match supplies no proof of the result. -/
def candidate : Term → Option (Nat × List Int)
  | .pick _ _ _ (.var (.free i _))
      (.bin .and (.app 1 (.cons (.node _ .list t) .nil)) _) _ =>
        (readParts t).map (i,·)
  | _ => none

def alias (j i : Nat) := Term.bin .eq (variableAt j) (variableAt i)

def conclusion (i : Nat) (xs : List Int) : Term :=
  .bin .eq (variableAt (i+2)) (output (answer xs))

def facts (g : Obligation) (i : Nat) (xs : List Int) : Bool :=
  between xs 0 255 &&
    (g.binders.any fun v => decide (v.id = i ∧ v.ty = resultTy)) &&
    decide (clause i xs ∈ g.hyps ∧ alias (i+1) i ∈ g.hyps ∧ alias (i+2) (i+1) ∈ g.hyps)

def supports (g : Obligation) (t : Term) (i : Nat) (xs : List Int) : Bool :=
  facts g i xs && (decide (t = conclusion i xs) || g.hyps.any fun h =>
    (candidate h).any fun (j,ys) =>
      decide (t = alias (i+2) (j+2) ∧ answer xs = answer ys) && facts g j ys)

def proves (g : Obligation) : Term → Bool
  | .bin .and x y => proves g x && proves g y
  | t => g.hyps.any fun h => (candidate h).any fun (i,xs) => supports g t i xs

variable {p : Program} [m : Meaning] {g : Obligation} {t : Term} {ρ : Valuation}

theorem value (model : EchoModel.Exact m)
    (typed : ∀ v ∈ g.binders, Fit p false v.ty (ρ v.name))
    (hyps : ∀ h ∈ g.hyps, h.holds p ρ) {i : Nat} {xs : List Int}
    (ok : facts g i xs = true) : (variableAt (i+2)).val p ρ = imageOption (answer xs) := by
  simp only [facts,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨safe,v,mem,id,ty⟩,call,first,second⟩ := ok
  have fit := typed v mem
  rw [Var.name,id,ty] at fit
  have exactValue := forced model (bytes safe) fit (hyps _ call)
  have x := hyps _ first
  have y := hyps _ second
  simp only [alias,Term.holdsEq,variableAt,Term.valVar] at x y ⊢
  exact y.trans (x.trans exactValue)

theorem leaf (model : EchoModel.Exact m)
    (typed : ∀ v ∈ g.binders, Fit p false v.ty (ρ v.name))
    (hyps : ∀ h ∈ g.hyps, h.holds p ρ) {i : Nat} {xs : List Int}
    (ok : supports g t i xs = true) : t.holds p ρ := by
  simp only [supports,Bool.and_eq_true,Bool.or_eq_true,List.any_eq_true,
    Option.any_eq_true,decide_eq_true_eq] at ok
  obtain ⟨left,rest⟩ := ok
  have answerLeft := value model typed hyps left
  rcases rest with rfl | ⟨_,_,⟨j,ys⟩,_,⟨rfl,same⟩,right⟩
  · exact answerLeft.trans (outputVal p ρ _).symm
  · rw [same] at answerLeft
    exact answerLeft.trans (value model typed hyps right).symm

theorem validClaim (model : EchoModel.Exact m)
    (typed : ∀ v ∈ g.binders, Fit p false v.ty (ρ v.name))
    (hyps : ∀ h ∈ g.hyps, h.holds p ρ)
    (ok : proves g t = true) : t.holds p ρ := by
  fun_induction proves g t with
  | case1 x y left right =>
    rw [Bool.and_eq_true] at ok
    exact ⟨left ok.1,right ok.2⟩
  | case2 =>
    simp only [List.any_eq_true,Option.any_eq_true] at ok
    obtain ⟨_,_,⟨i,xs⟩,_,proof⟩ := ok
    exact leaf model typed hyps proof

def inferred (g : Obligation) : Bool :=
  decide (g.cls = .assertion) && proves g g.claim

theorem valid (model : EchoModel.Exact m) (ok : inferred g = true) : g.Valid p := by
  intro ρ typed hyps
  exact validClaim model typed hyps (Bool.and_eq_true_iff.mp ok).2

def admitted (p : Program) (g : Obligation) : Bool :=
  EchoModel.check p && (inferred g || decide (row g ∈ allRows))

theorem sound (eqs : Follows p m) (ok : admitted p g = true) : g.Valid p := by
  simp only [admitted,EchoModel.check,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨_,decimal⟩,port⟩,pass⟩ := ok
  have model : EchoModel.Exact m := fun xs h =>
    ⟨EchoDecimal.value eqs decimal xs h,EchoPort.truth eqs decimal port xs h⟩
  rcases pass with yes | old
  · exact valid model yes
  · exact EchoRows.valid (complete _ old) model

def selection : List Nat := [11,17,19]

def caller (p : Program) (i n : Nat) : Bool :=
  p.fns[i]?.any fun f => (goals p f).any fun gs => gs.length == n && gs.all inferred

def check (p : Program) : Bool :=
  caller p 11 1 && caller p 19 5 && EchoRows.accepts allRows p 17 &&
    Subset.passes p selection (admitted p)

def verify (bs : List UInt8) := (Subset.readCore bs).any check

omit m in
theorem certified {bs : List UInt8} (ok : verify bs = true) : Subset.Certified bs selection := by
  obtain ⟨p,read,pass⟩ := (Option.any_eq_true ..).mp ok
  apply Subset.certified (test := admitted) (fun _ _ eqs _ => sound eqs)
  exact (Option.any_eq_true ..).mpr ⟨p,read,(Bool.and_eq_true_iff.mp pass).2⟩

#print axioms valid
#print axioms sound
#print axioms certified
end Makoto.S1.Raw.Full.Goal.EchoPortLiteral
