import HostSearchReturn

/-! A finite literal search request. A successful return denotes a
    matching element, and an absent return excludes every index. -/
namespace Makoto.S1.Raw.Full.Goal.Search
open Schema ArrayRecipe
set_option autoImplicit false
set_option maxHeartbeats 1800000

def contents : List Int → Term
  | [] => .nil
  | n::ns => .cons (.int n) (contents ns)

def literal (xs : List Int) := Term.node (array xs.length) .list (contents xs)
def values (xs : List Int) := Image.node .list (xs.map Image.int)

theorem item {xs : List Int} {i : Int} (lo : 0 ≤ i) (hi : i < xs.length) :
    elem (values xs) i = .int (xs[i.toNat]'(by omega)) := by
  have h : i.toNat < xs.length := by omega
  simp [elem,values,nth,Image.children,lo,h]

theorem orderedValues {xs : List Int} (ok : List.Pairwise (· ≤ ·) xs) : Ordered (values xs) := by
  simp only [Ordered,values,Image.children,List.length_map]
  intro i lo hi j low high
  change (elem (values xs) i).num ≤ (elem (values xs) j).num
  rw [item lo hi,item (by omega : 0 ≤ j) high,num,num]
  by_cases h : i = j
  · subst j; exact Int.le_refl _
  · exact List.pairwise_iff_getElem.mp ok _ _ _ _ (by omega)

section
variable [Meaning] {p : Schema.Program} {ρ : Valuation}

theorem literalVal (xs : List Int) : (literal xs).val p ρ = values xs := by
  suffices h : ((contents xs).val p ρ).children = xs.map Image.int by
    rw [literal,Term.valNode,h]; rfl
  induction xs with
  | nil => rfl
  | cons i xs ih => rw [contents,Term.valCons,Image.children,Term.valInt,ih,List.map_cons]

theorem literalStable (xs : List Int) : Stable p ρ (literal xs) (values xs) :=
  fun _ _ => literalVal xs

theorem intStable (k : Int) : Stable p ρ (.int k) (.int k) := fun _ _ => rfl

end

def sortedRow (xs : List Int) (i : Nat) (ok : List.Pairwise (· ≤ ·) xs) : Rule :=
  let a := v i (array xs.length)
  ⟨[eq a (literal xs)],ordered a,[],by
    intro _ p ρ model _ h
    have source := h _ (List.mem_cons_self ..)
    rw [eq,Term.holdsEq,literalVal] at source
    rw [sortedHold model,source]
    exact orderedValues ok⟩

def bounded (x : Term) := Term.all 0 usize (.bin .imp (eq x (someResult (b 0))) (within (b 0)))

inductive Witness (xs : List Int) (k : Int) : Image → Prop where
  | present (i : Int) (lo : 0 ≤ i) (hi : i < xs.length)
      (hit : elem (values xs) i = .int k) : Witness xs k (.node .some [.int i])
  | absent (miss : ∀ i : Int, 0 ≤ i → i < xs.length → elem (values xs) i ≠ .int k) :
      Witness xs k (.node .none [])

def request (xs : List Int) (k : Int) :=
  let a := v 0 (array xs.length)
  [eq a (literal xs),bounded (o 1),result a (.int k) (o 1),eq (o 2) (o 1),eq (o 3) (o 2)]

private theorem answer [Meaning] {p : Schema.Program} {ρ : Valuation} {xs : List Int} {k : Int}
    (typed : carriers p ρ [(1,opt)]) (h : Given p ρ (request xs k)) :
    Witness xs k (ρ (.free 3 opt)) := by
  simp only [request,givenCons,givenNil,and_true,eq,Term.holdsEq,Term.valVar,v,o,literalVal] at h
  obtain ⟨input,limits,post,two,three⟩ := h
  change (result (v 0 (array xs.length)) (.int k) (o 1)).holds p ρ at post
  rw [three,two]
  have stable : Stable p ρ (v 0 (array xs.length)) (values xs) := input ▸ variableStable _ _
  have fit : Fit p false opt (ρ (.free 1 opt)) := typed (1,opt) (by simp)
  generalize he : ρ (.free 1 opt) = d at fit ⊢
  change (o 1).val p ρ = d at he
  cases fit with
  | none =>
    rw [absent (p := p) (ρ := ρ) (r := o 1) stable (intStable k) he] at post
    apply Witness.absent
    simpa only [values,Image.children,List.length_map] using post
  | @some _ d carrier =>
    cases carrier with
    | @int _ i _ =>
      rw [present (p := p) (ρ := ρ) (r := o 1) stable (intStable k) he] at post
      rw [bounded,Term.holdsAll] at limits
      have rule := limits (.int i) (.int (by simp))
      rw [Term.holdsImp] at rule
      have low := rule (by
        simp [o,eq,someResult,b,v,Valuation.with,Image.children] at he ⊢
        exact he)
      refine Witness.present i ?_ ?_ post.2
      · rw [within,Term.holdsAnd] at low
        simpa [pos,le,b,Valuation.with,num] using low.1
      · simpa only [num,values,Image.children,List.length_map] using post.1

private def testHit : Rule :=
  ⟨request [2,4,6] 4,eq (o 3) (someResult (.int 1)),[(1,opt)],by
    intro _ p ρ _ typed h
    have a := answer typed h
    simp [eq,o,v,someResult,Image.children]
    generalize ρ (.free 3 opt) = d at a ⊢
    cases a with
    | absent miss => exact (miss 1 (by decide) (by decide) rfl).elim
    | present i lo hi hit =>
      simp only [List.length_cons,List.length_nil] at hi
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl|rfl|rfl
      · exact (show elem (values [2,4,6]) 0 ≠ .int 4 by intro h; have k := congrArg Image.num h; contradiction) hit |>.elim
      · rfl
      · exact (show elem (values [2,4,6]) 2 ≠ .int 4 by intro h; have k := congrArg Image.num h; contradiction) hit |>.elim⟩

private def testMiss : Rule :=
  ⟨request [2,4,6] 5,eq (o 3) noResult,[(1,opt)],by
    intro _ p ρ _ typed h
    have a := answer typed h
    simp [eq,o,v,noResult]
    generalize ρ (.free 3 opt) = d at a ⊢
    cases a with
    | absent => rfl
    | present i lo hi hit =>
      simp only [List.length_cons,List.length_nil] at hi
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      have wrong := congrArg Image.num hit
      rcases this with rfl|rfl|rfl <;> contradiction⟩

private def duplicates : Rule :=
  ⟨request [2,2,2,2] 2,.bin .ne (o 3) noResult,[(1,opt)],by
    intro _ p ρ _ typed h
    have a := answer typed h
    simp [o,v,noResult]
    generalize ρ (.free 3 opt) = d at a ⊢
    cases a with
    | absent miss => exact (miss 0 (by decide) (by decide) rfl).elim
    | present => simp⟩

def rows : List (List Rule) :=
  let six := sortedRow [1,3,5,7,9,11] 0 (by decide)
  let three := sortedRow [2,4,6] 0 (by decide)
  [[],[],[],[],[],[here (within (u 1))],
    [six,six,six,six,sortedRow [] 9 (by decide),six,here (within (u 14))],
    [three,testHit],[three,testMiss],[sortedRow [2,2,2,2] 0 (by decide),duplicates],searchRows]

end Makoto.S1.Raw.Full.Goal.Search
