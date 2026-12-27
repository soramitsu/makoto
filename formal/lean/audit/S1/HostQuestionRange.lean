import DataGoalGen
import HostQuestionFacts

/-! Checked byte ranges in the optional host comparison. Both questions
    refer to the incoming state. The checked versions and their facts
    are available only on the success edge. -/
namespace Makoto.S1.Raw.Full.HostQuestions
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable (p : Schema.Program) (f : Func)

def indexLocal (l : Nat) : Bool :=
  (f.locals[l]?).any fun d => !d.ghost && decide (d.ty = .Int .Usize)

def rangeGoals (σ : Sym) (site : Nat) (buf lo hi : Term) : List Obligation :=
  [σ.raise site .bounds (lo.le hi),σ.raise site .bounds (hi.le buf.len)]

def checkRange (site n : Nat) (vers : List Nat) (σ : Sym) (q : Schema.Place)
    (lo hi : Schema.Operand) (a b : Nat) : Option Out := do
  guard (q.proj.isEmpty && a != b && indexLocal f a && indexLocal f b)
  guard (intOf f lo = some .Usize ∧ intOf f hi = some .Usize)
  let l ← Goal.operand σ lo
  let h ← Goal.operand σ hi
  let (ty,buf) ← Goal.place p f σ q
  guard (lends p ty byteSlice)
  let (τ,vers) ← define p f n vers (σ.moved [lo,hi]) a l
  let x ← τ.at a
  let (υ,vers) ← define p f (n+1) vers τ b h fun y => [x.le y,y.le buf.len]
  return ⟨some υ,[],rangeGoals σ site buf l h,2,vers⟩

/-- Demand the facts for these exact symbolic versions. A later
    overwrite of either endpoint or the buffer invalidates the match. -/
def checkedLoan (σ : Sym) (buf lo hi : Term) : Option Term := do
  guard (lo.range .Usize ∈ σ.facts ∧ lo.le hi ∈ σ.facts ∧ hi.le buf.len ∈ σ.facts)
  return .loan buf lo hi

def pass (σ : Sym) (g : Func) (k : Nat) : ParamMode → Arg → Option Term
  | .Ref,.Shared ⟨l,[.Range a b]⟩ => do
    guard (a != b && indexLocal f a && indexLocal f b)
    let fromDecl ← f.locals[l]?
    let toDecl ← g.locals[k]?
    guard (lends p fromDecl.ty byteSlice && decide (toDecl.ty = byteSlice))
    checkedLoan σ (← σ.at l) (← σ.at a) (← σ.at b)
  | mode,arg => Goal.passes p f σ g k mode arg

def inputs (σ : Sym) (g : Func) : Nat → List Param → List Arg → Option (List Term)
  | _,[],[] => some []
  | k,q::qs,a::as => do
    let t ← pass p f σ g k q.mode a
    return t :: (← inputs σ g (k+1) qs as)
  | _,_,_ => none

variable [Meaning] {σ : Sym} {ρ : Valuation} {xs : List Int} {buf lo hi t : Term}

theorem rangeBounds {site : Nat}
    (valid : ∀ g ∈ rangeGoals σ site buf lo hi, Obligation.Valid p g)
    (fit : ∀ x ∈ σ.binders, Fit p false x.ty (ρ x.name))
    (facts : ∀ h ∈ σ.facts, h.holds p ρ)
    (read : buf.val p ρ = bytes xs) :
    (lo.val p ρ).num ≤ (hi.val p ρ).num ∧ (hi.val p ρ).num ≤ Seq.len xs := by
  have left := valid _ (List.mem_cons_self ..) ρ fit facts
  have right := valid _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) ρ fit facts
  simpa [Sym.raise,read,bytes,Seq.len] using And.intro left right

theorem loanValue (ok : checkedLoan σ buf lo hi = some t)
    (facts : ∀ h ∈ σ.facts, h.holds p ρ)
    (read : buf.val p ρ = bytes xs) :
    0 ≤ (lo.val p ρ).num ∧ (lo.val p ρ).num ≤ (hi.val p ρ).num ∧
    (hi.val p ρ).num ≤ Seq.len xs ∧
    t.val p ρ = bytes (V2.list_slice xs (lo.val p ρ).num (hi.val p ρ).num) ∧
    (t.len.val p ρ).num = (hi.val p ρ).num - (lo.val p ρ).num := by
  simp only [checkedLoan,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,⟨low,order,last⟩,rfl⟩ := ok
  have a : 0 ≤ (lo.val p ρ).num := (Term.holdsAnd.mp (facts _ low)).1
  have b := Term.holdsLe.mp (facts _ order)
  have c : (hi.val p ρ).num ≤ Seq.len xs := by simpa [read,bytes,Seq.len] using facts _ last
  refine ⟨a,b,c,?_,?_⟩
  · simp [read,bytes,V2.list_slice,List.map_take,List.map_drop]
  · simp [read,bytes,List.length_take,List.length_drop]
    unfold Seq.len at c
    omega

#print axioms rangeBounds
#print axioms loanValue
end Makoto.S1.Raw.Full.HostQuestions
