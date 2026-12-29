import DataScalarExamples

/-! Closed integer expressions, literal arrays and finite bounds for
    mathematical integer quantifiers in contract example questions. -/
namespace Makoto.S1.Raw.Full.Goal.ArrayExamples
open Schema
set_option autoImplicit false
set_option maxHeartbeats 1500000

abbrev Binding := Option (Nat × Int)
def Matches (ρ : Valuation) (env : Binding) : Prop :=
  ∀ i z, env = some (i,z) → ρ (.bound i) = .int z

private def literal : (a : Term) → Option {xs : List Int //
    ∀ [Meaning] (p : Schema.Program) (ρ : Valuation), (a.val p ρ).children = xs.map Image.int}
  | .nil => some ⟨[],by intro _ p ρ; rfl⟩
  | .cons (.int z) tail => do
    let ⟨xs,ok⟩ ← literal tail
    return ⟨z :: xs,by intro _ p ρ; rw [Term.valCons,Term.valInt,Image.children,ok,List.map_cons]⟩
  | _ => none

private def atIndex (xs : List Int) (i : Int) : Int :=
  if 0 ≤ i then (xs[i.toNat]?).getD 0 else 0

private theorem index (xs : List Int) (i : Int) (p : Schema.Program) (t : IntTy) :
    nth (default p (.Int t)) (xs.map Image.int) i = Image.int (atIndex xs i) := by
  have hz : default p (.Int t) = Image.int 0 := rfl
  simp only [nth,atIndex,hz,List.getElem?_map]
  split
  · cases xs[i.toNat]? <;> rfl
  · rfl

def integer (env : Binding) : (a : Term) → Option {z : Int //
    ∀ [Meaning] (p : Schema.Program) (ρ : Valuation), Matches ρ env → a.val p ρ = .int z}
  | .int z => some ⟨z,by intro _ p ρ _; rfl⟩
  | .var (.bound i) => do
    match env with
    | none => none
    | some (j,z) =>
      if e : i = j then some ⟨z,by intro _ p ρ ok; subst j; exact ok i z rfl⟩ else none
  | .len (.node _ .list a) => do
    let ⟨xs,ok⟩ ← literal a
    return ⟨xs.length,by
      intro _ p ρ _
      rw [Term.valLen,Term.valNode,Image.children,ok,List.length_map]⟩
  | .get (.Int t) (.node _ .list a) i => do
    let ⟨xs,ok⟩ ← literal a
    let ⟨z,good⟩ ← integer env i
    return ⟨atIndex xs z,by
      intro _ p ρ h
      rw [Term.valGet,Term.valNode,good p ρ h,Image.children,ok]
      exact index xs z p t⟩
  | .bin op a b => do
    let ⟨x,hx⟩ ← integer env a
    let ⟨y,hy⟩ ← integer env b
    return ⟨numeric op x y,by
      intro _ p ρ h
      rw [Term.valBin,hx p ρ h,hy p ρ h]
      rfl⟩
  | _ => none

theorem noBinding (ρ : Valuation) : Matches ρ none := by
  intro _ _ h
  contradiction

theorem bound (ρ : Valuation) (i : Nat) (z : Int) :
    Matches (ρ.with (.bound i) (.int z)) (some (i,z)) := by
  intro j w h
  cases h
  simp [Valuation.with]

/-- The bound may be computed only from closed terms. Neither endpoint
    can depend on the quantified index or an unchecked outer variable. -/
private def interval (i : Nat) (a b : Term) : Option {n : Nat //
    ∀ [Meaning] (p : Schema.Program) (ρ : Valuation) (z : Int), Matches ρ (some (i,z)) →
      a.holds p ρ → b.holds p ρ → 0 ≤ z ∧ z < n} :=
  match a,b with
  | .bin .le lo (.var (.bound j)),.bin .lt (.var (.bound k)) hi => do
    let ⟨l,low⟩ ← integer none lo
    let ⟨r,high⟩ ← integer none hi
    if ok : i = j ∧ i = k ∧ 0 ≤ l then
      return ⟨r.toNat,by
        intro _ p ρ z env
        obtain ⟨rfl,rfl,nonneg⟩ := ok
        simp only [Term.holdsLe,Term.holdsLt,low p ρ (noBinding ρ),high p ρ (noBinding ρ),
          Term.valVar,env _ _ rfl,Image.int,Image.num]
        omega⟩
    else none
  | _,_ => none

def extent (i : Nat) : (a : Term) → Option {n : Nat //
    ∀ [Meaning] (p : Schema.Program) (ρ : Valuation) (z : Int), Matches ρ (some (i,z)) →
      (0 ≤ z → z < n → a.holds p ρ) → a.holds p ρ}
  | .bin .imp (.bin .and a b) _ => do
    let ⟨n,ok⟩ ← interval i a b
    return ⟨n,by
      intro _ p ρ z env h
      simp only [Term.holdsImp,Term.holdsAnd] at *
      intro both
      obtain ⟨l,r⟩ := ok p ρ z env both.1 both.2
      exact h l r both⟩
  | .bin .imp a (.bin .imp b _) => do
    let ⟨n,ok⟩ ← interval i a b
    return ⟨n,by
      intro _ p ρ z env h
      simp only [Term.holdsImp] at *
      intro left right
      obtain ⟨l,r⟩ := ok p ρ z env left right
      exact h l r left right⟩
  | _ => none

end Makoto.S1.Raw.Full.Goal.ArrayExamples
