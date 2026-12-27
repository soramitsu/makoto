import EchoParse

/-! Interpret the carriers of the parser's generated obligations. These
    binders have loose fit. Their range conditions belong to the hypotheses. -/
namespace Makoto.S1.Raw.Full.Goal.EchoRows
open Schema
set_option autoImplicit false

def imageList (xs : List Int) : Image := .node .list (xs.map Image.int)

def imageOption : Option Int → Image
  | none => .node .none []
  | some n => .node .some [.int n]

variable {p : Program} {x : Image} {t : IntTy} {xs ys : List Int}

theorem fitInt (h : Fit p false (.Int t) x) : ∃ n, x = .int n := by
  cases h; exact ⟨_,rfl⟩

theorem fitMath (h : Fit p false .MathInt x) : ∃ n, x = .int n := by
  cases h; exact ⟨_,rfl⟩

theorem fitBool (h : Fit p false .Bool x) : ∃ b, x = .bool b := by
  cases h; exact ⟨_,rfl⟩

theorem fitOption (h : Fit p false (.Option (.Int .U16)) x) : ∃ o, x = imageOption o := by
  cases h with
  | none => exact ⟨none,rfl⟩
  | some inner =>
    obtain ⟨n,rfl⟩ := fitInt inner
    exact ⟨some n,rfl⟩

theorem fitList (h : Fit p false (.Slice (.Int .U8)) x) : ∃ vs, x = imageList vs := by
  cases h with
  | @slice _ vs _ typed =>
    refine ⟨vs.map Image.num,?_⟩
    have back : (vs.map Image.num).map Image.int = vs := by
      rw [List.map_map]
      refine Eq.trans (b := vs.map id) (List.map_congr_left ?_) (by simp)
      intro v mem
      obtain ⟨n,rfl⟩ := fitInt (typed v mem)
      rfl
    rw [imageList,back]

@[simp] theorem intEq {a b : Int} : Image.int a = Image.int b ↔ a = b := by
  simp [Image.int]

@[simp] theorem boolEq {a b : Bool} : Image.bool a = Image.bool b ↔ a = b := by
  simp [Image.bool]

@[simp] theorem listEq : imageList xs = imageList ys ↔ xs = ys := by
  refine ⟨fun eq => ?_,congrArg imageList⟩
  have back := congrArg (fun v => v.children.map Image.num) eq
  simpa [imageList,List.map_map,Function.comp_def] using back

@[simp] theorem optionEq {a b : Option Int} : imageOption a = imageOption b ↔ a = b := by
  cases a <;> cases b <;> simp [imageOption]

@[simp] theorem optionSome {n : Int} : Image.node .some [.int n] = imageOption (some n) := rfl

@[simp] theorem optionNone : Image.node .none [] = imageOption none := rfl

@[simp] theorem get (p : Program) (xs : List Int) (i : Int) :
    nth (Goal.default p (.Int .U8)) (imageList xs).children i = .int (Makoto.Seq.get xs i) :=
  EchoDecimal.get p xs i

@[simp] theorem len (xs : List Int) :
    ((imageList xs).children.length : Int) = Makoto.Seq.len xs := by
  simp only [imageList,Image.childrenNode,List.length_map,Makoto.Seq.len]

@[simp] theorem imageSet (xs : List Int) (i v : Int) :
    Image.node .list (replace (imageList xs).children i (.int v)) =
      imageList (Makoto.Seq.update xs i v) := by
  simp only [imageList,Image.childrenNode,replace,Makoto.Seq.update]
  split <;> simp [List.map_set]

@[simp] theorem judgedEq (P : Prop) [Decidable P] : judged P = .bool (decide P) := by
  by_cases h : P <;> simp [judged,h]

variable {ρ : Valuation} {k : Nat} {a : Term} {P : Image → Prop}

@[simp] theorem withFree {j : Nat} {ty : Ty} :
    ρ.with (.bound k) x (.free j ty) = ρ (.free j ty) := by simp [Valuation.with]

@[simp] theorem withBound : ρ.with (.bound k) x (.bound k) = x := by simp [Valuation.with]

@[simp] theorem allInt : (∀ d, Fit p false (.Int t) d → P d) ↔ ∀ i : Int, P (.int i) := by
  refine ⟨fun h i => h _ (.int (by simp)),fun h d fit => ?_⟩
  obtain ⟨n,rfl⟩ := fitInt fit
  exact h n

@[simp] theorem allMath : (∀ d, Fit p false .MathInt d → P d) ↔ ∀ i : Int, P (.int i) := by
  refine ⟨fun h i => h _ .math,fun h d fit => ?_⟩
  obtain ⟨n,rfl⟩ := fitMath fit
  exact h n

@[simp] theorem holdsAllInt [Meaning] : (Term.all k (.Int t) a).holds p ρ ↔
    ∀ i : Int, a.holds p (ρ.with (.bound k) (.int i)) := by
  rw [Term.holdsAll,allInt]

@[simp] theorem holdsAllMath [Meaning] : (Term.all k .MathInt a).holds p ρ ↔
    ∀ i : Int, a.holds p (ρ.with (.bound k) (.int i)) := by
  rw [Term.holdsAll,allMath]

/-- Evaluate the two Option branches of the generated return goal. The
    payload is scoped under bound name 1 in the successful branch. -/
theorem resultClause [m : Meaning] {o : Option Int}
    (arg : ρ (.free 0 (.Slice (.Int .U8))) = imageList xs)
    (result : ρ (.free k (.Option (.Int .U16))) = imageOption o)
    (bytes : EchoParse.Bytes xs) (exactModel : EchoModel.Exact m) :
    (Term.pick (.Option (.Int .U16)) (some 1) (some 1) (.var (.free k (.Option (.Int .U16))))
      (.bin .and (.app 1 (.cons (.var (.free 0 (.Slice (.Int .U8)))) .nil))
        (.bin .eq (.var (.bound 1)) (.app 0 (.cons (.var (.free 0 (.Slice (.Int .U8))))
          (.cons (.len (.var (.free 0 (.Slice (.Int .U8))))) .nil)))))
      (.pick (.Option (.Int .U16)) (some 0) none (.var (.free k (.Option (.Int .U16))))
        (.not (.app 1 (.cons (.var (.free 0 (.Slice (.Int .U8)))) .nil))) (.prop false))).holds p ρ ↔
      Makoto.S1.WindowsValues.returned xs o := by
  have dec : ∀ i : Int, Meaning.value 0 [imageList xs,.int i] =
      .int (MakotoPkg.m_echo.sf_decimal xs i) := (exactModel xs bytes).1
  have valid : Meaning.truth 1 [imageList xs] ↔ MakotoPkg.m_echo.sf_valid_port xs :=
    (exactModel xs bytes).2
  cases o <;> simp [Term.holdsPick,result,tagged,Valuation.opened,inside,chosen,Term.holdsApp,
    Term.valApp,arg,valid,dec,Makoto.S1.WindowsValues.returned,imageOption,-optionNone,-optionSome]

end Makoto.S1.Raw.Full.Goal.EchoRows
