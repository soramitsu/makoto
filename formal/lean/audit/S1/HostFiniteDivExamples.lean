import HostFiniteDivRem

/-! Read the signed operands and proposed optional result. Rebuild
    the exact question list, including the sign and every range check. -/
namespace Makoto.S1.HostReserve.VC.Package.DivRem
open Schema Raw Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192


open ExampleGoals

structure Example where
  n : Int
  d : Int
  answer : Option Int

def Example.term (e : Example) : Term :=
  match e.answer with
  | some v => present (.int v)
  | none => absent

def Example.expected (e : Example) (a : Part) : Option Int :=
  if legal e.n e.d then some (a.result e.n e.d) else none

def Example.typed (e : Example) :=
  Data.inRange .I32 e.n && Data.inRange .I32 e.d && e.answer.all (Data.inRange .I32)

def Example.range (e : Example) : Term :=
  let x := Term.var (.bound 0)
  ((Term.int e.n).range .I32).and (((Term.int e.d).range .I32).and
    (.all 0 intTy ((e.term.eq (present x)).imp (x.range .I32))))

def Example.questions (e : Example) (a : Part) : List Term :=
  let assertion := contract a (.int e.n) (.int e.d) e.term
  [e.range, if e.answer = e.expected a then assertion else .not assertion]

def parse : List Term → Option Example
  | [.bin .and (.bin .and (.bin .le _ (.int n)) _)
      (.bin .and (.bin .and (.bin .le _ (.int d)) _)
        (.all _ _ (.bin .imp (.bin .eq answer _) _))),_] =>
    match answer with
    | .node _ .some (.cons (.int z) .nil) => some ⟨n,d,some z⟩
    | .node _ .none .nil => some ⟨n,d,none⟩
    | _ => none
  | _ => none

def checkExample (qs : List Term) : Bool :=
  (parse qs).any fun e => e.typed &&
    decide (qs = e.questions .quotient ∨ qs = e.questions .remainder)

def examples (p : Schema.Program) : Bool :=
  p.examples.all fun e => (ExampleGoals.questions p e).any checkExample

variable {p : Schema.Program} {ρ : Valuation} {e : Example} [Meaning]

theorem typedRange (ok : e.typed = true) : e.range.holds p ρ := by
  simp only [Example.typed,Bool.and_eq_true] at ok
  obtain ⟨⟨n,d⟩,bound⟩ := ok
  simp only [Example.range,Term.holdsAnd,Term.holdsAll,Term.holdsImp,Term.holdsEq]
  refine ⟨rangeHolds.mpr n,rangeHolds.mpr d,?_⟩
  intro x _ equal
  apply rangeHolds.mpr
  simp only [Example.term] at equal
  cases result : e.answer with
  | none => simp [result,absent,present] at equal
  | some v =>
    simp only [result,Option.all_some] at bound
    simp [result,present,Valuation.with] at equal
    subst x
    exact bound

theorem assertion (law : Equations) (e : Example) (a : Part) :
    (contract a (.int e.n) (.int e.d) e.term).holds p ρ ↔ e.answer = e.expected a := by
  unfold Example.term
  cases e.answer with
  | some v =>
    rw [someContract (v := .int v) law a rfl (n := e.n) (d := e.d) rfl rfl]
    unfold Example.expected
    split <;> simp_all [Image.int]
  | none =>
    rw [noneContract law a rfl (n := e.n) (d := e.d) rfl rfl]
    unfold Example.expected
    split <;> simp_all

theorem questionsHold (law : Equations) (a : Part) (ok : e.typed = true) :
    ∀ t ∈ e.questions a, t.holds p ρ := by
  intro t mem
  simp only [Example.questions,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · exact typedRange ok
  · split
    · exact (assertion law _ _).mpr (by assumption)
    · rw [Term.holdsNot,assertion law]
      assumption

theorem examplesValid (law : Equations) (ok : examples p = true) : Scalar.Verified p := by
  intro e he
  have checked := List.all_eq_true.mp ok e he
  unfold ExampleGoals.questions at checked
  cases made : plan p e with
  | none => simp [made] at checked
  | some q =>
    simp only [made,Option.map_some,Option.any_some,checkExample,Option.any_eq_true,
      Bool.and_eq_true,decide_eq_true_eq] at checked
    refine ⟨q,rfl,fun ρ => ?_⟩
    rw [← Scalar.sign made,← ExampleGoals.meaning]
    obtain ⟨u,_,typed,yes | yes⟩ := checked
    · rw [yes]
      exact questionsHold law _ typed
    · rw [yes]
      exact questionsHold law _ typed

#print axioms examplesValid
end Makoto.S1.HostReserve.VC.Package.DivRem
