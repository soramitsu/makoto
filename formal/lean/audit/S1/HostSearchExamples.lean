import HostSearchCalls
import HostArrayExamples
import DataSpecQuestions

/-! Check the specification questions and the concrete contract examples
    separately from the body rows. Each comparison includes every question. -/
namespace Makoto.S1.Raw.Full.Goal.Search
open Schema ExampleGoals
set_option autoImplicit false
set_option maxHeartbeats 2500000

def specRows : List Rule := [
  here (endpoint (v 1 mint)),
  simple [endpoint (v 1 mint),between (v 1 mint) (v 2 mint) list.len] (endpoint (v 2 mint)) (by
    intro _ p ρ h
    simp [endpoint,between,lt,pos,le] at h ⊢
    omega)]

def spec (p : Schema.Program) : Bool :=
  (SpecQuestions.goals p 0).any fun qs => row specRows (qs.map (·.obligation))

theorem specSound [Meaning] {p : Schema.Program} (model : Exact) (ok : spec p = true) :
    ∃ qs, SpecQuestions.goals p 0 = some qs ∧ ∀ q ∈ qs, q.obligation.Valid p := by
  obtain ⟨qs,done,pass⟩ := (Option.any_eq_true ..).mp ok
  exact ⟨qs,done,fun q h => allRows model pass _ (List.mem_map_of_mem h)⟩

def reply : Option Nat → Term
  | none => noResult
  | some n => someResult (.int n)

def outcome (xs : List Int) (k : Int) : Option Nat → Prop
  | none => k ∉ xs
  | some i => xs[i]? = some k

section
variable [Meaning] {p : Schema.Program} {ρ : Valuation}

theorem answerIff (xs : List Int) (k : Int) (r : Option Nat) :
    (result (literal xs) (.int k) (reply r)).holds p ρ ↔ outcome xs k r := by
  cases r with
  | none =>
    rw [absent (r := reply none) (literalStable xs) (intStable k) rfl]
    change (∀ i : Int, 0 ≤ i → i < (xs.map Image.int).length →
      elem (values xs) i ≠ Image.int k) ↔ k ∉ xs
    rw [List.length_map]
    constructor
    · intro h mem
      obtain ⟨j,hj,ok⟩ := List.mem_iff_getElem.mp mem
      apply h j (by omega) (by omega)
      rw [item (by omega) (by omega)]
      simpa using congrArg Image.int ok
    · intro absent i lo hi same
      rw [item lo hi] at same
      have atIndex : (xs[i.toNat]'(by omega)) = k := by simpa [Image.int] using same
      exact absent (atIndex ▸ List.getElem_mem _)
  | some n =>
    rw [present (r := reply (some n)) (x := .int n) (literalStable xs) (intStable k) rfl]
    change ((n : Int) < (xs.map Image.int).length ∧ elem (values xs) n = Image.int k) ↔
      xs[n]? = some k
    rw [List.length_map]
    by_cases hi : n < xs.length
    · rw [item (by omega) (by omega)]
      simp [hi,Image.int]
    · simp [hi]

private theorem outputOK {r : Option Nat} (ok : ∀ i ∈ r, (i : Int) ≤ 18446744073709551615) :
    (bounded (reply r)).holds p ρ := by
  rw [bounded,Term.holdsAll]
  intro d hd
  cases r with
  | none =>
    simp [reply,noResult,eq,someResult]
  | some i =>
    cases hd with
    | @int _ n _ =>
      have hi := ok i rfl
      simp [reply,eq,someResult,b,within,pos,le,Image.children,Valuation.with,Image.int,Image.num]
      omega

end

structure Test where
  xs : List Int
  key : Int
  result : Option Nat
  positive : Bool
  ordered : List.Pairwise (· ≤ ·) xs
  range : ∀ i ∈ result, (i : Int) ≤ 18446744073709551615
  correct : outcome xs key result ↔ positive = true

def casesToCheck : List Test := [
  ⟨[1,3,5],3,some 1,true,by decide,by simp,by simp [outcome]⟩,
  ⟨[1,3,5],4,none,true,by decide,by simp,by simp [outcome]⟩,
  ⟨[],7,none,true,by decide,by simp,by simp [outcome]⟩,
  ⟨[2,2,2],2,none,false,by decide,by simp,by simp [outcome]⟩,
  ⟨[1,3,5],4,some 0,false,by decide,by simp,by simp [outcome]⟩]

def Test.post (t : Test) := Search.result (literal t.xs) (.int t.key) (reply t.result)

def Test.questions (t : Test) (a b : Term) : List Term :=
  [.bin .and a (.bin .and b (bounded (reply t.result))),Search.ordered (literal t.xs),
    if t.positive then t.post else .not t.post]

def Test.check (t : Test) (qs : List Term) : Bool :=
  match qs with
  | .bin .and a (.bin .and b _) :: _ =>
    decide (qs = t.questions a b) && (ArrayExamples.evaluate 128 none a).any Subtype.val &&
      (ArrayExamples.evaluate 128 none b).any Subtype.val
  | _ => false

theorem Test.sound [Meaning] {p : Schema.Program} (model : Exact) {qs : List Term} {t : Test}
    (checked : t.check qs = true) (ρ : Valuation) : ∀ q ∈ qs, q.holds p ρ := by
  unfold Test.check at checked
  split at checked
  · rename_i a b _ _
    simp only [Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true] at checked
    obtain ⟨⟨same,x,_,xa⟩,y,_,yb⟩ := checked
    have hx := (x.property p ρ (ArrayExamples.noBinding ρ)).mpr xa
    have hy := (y.property p ρ (ArrayExamples.noBinding ρ)).mpr yb
    rw [same]
    simp only [Test.questions,List.forall_mem_cons,Term.holdsAnd]
    refine ⟨⟨hx,hy,outputOK t.range⟩,?_,?_,by simp⟩
    · rw [sortedHold model,literalVal]
      exact orderedValues t.ordered
    · have h : t.post.holds p ρ ↔ t.positive = true := (answerIff ..).trans t.correct
      split
      · exact h.mpr (by assumption)
      · rw [Term.holdsNot]
        exact fun ok => by have := h.mp ok; contradiction
  · contradiction

def examples (p : Schema.Program) : Bool :=
  p.examples.length == casesToCheck.length && p.examples.zipIdx.all fun (e,i) =>
    (ExampleGoals.questions p e).any fun qs => casesToCheck[i]?.any (fun t => t.check qs)

theorem exampleSound [Meaning] {p : Schema.Program} (model : Exact) (ok : examples p = true) :
    ExampleGoals.Scalar.Verified p := by
  intro e he
  obtain ⟨i,hidx⟩ := List.mem_iff_getElem?.mp he
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 (e,i)
    (List.mk_mem_zipIdx_iff_getElem?.mpr hidx)
  obtain ⟨qs,made,yes⟩ := (Option.any_eq_true ..).mp h
  obtain ⟨t,_,checked⟩ := (Option.any_eq_true ..).mp yes
  unfold ExampleGoals.questions at made
  obtain ⟨q,found,rfl⟩ := Option.map_eq_some_iff.mp made
  refine ⟨q,found,fun ρ => ?_⟩
  rw [← Scalar.sign found,← ExampleGoals.meaning]
  exact Test.sound model checked ρ

end Makoto.S1.Raw.Full.Goal.Search
