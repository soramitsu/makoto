import HostWorkspaceRows

/-! Exact workspace claims with a sufficient subset of the original hypotheses.
    The checker binds every use to a position in the regenerated Core goals.
    Repeated bounds use one arithmetic argument for all literal indices. -/
namespace Makoto.S1.Raw.Full.Goal.WorkspaceRows
open Schema WorkspaceModel ArrayRecipe
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6144

abbrev u8 := Schema.Ty.Int .U8
abbrev usize := Schema.Ty.Int .Usize
abbrev mint := Schema.Ty.MathInt
abbrev bool := Schema.Ty.Bool
abbrev byteSlice := Schema.Ty.Slice u8
abbrev b (i : Nat) := Term.var (.bound i)
abbrev v (i : Nat) (ty : Schema.Ty) := Term.var (.free i ty)

private theorem intEq {a b : Int} : Image.int a = Image.int b ↔ a = b :=
  ⟨fun h => congrArg Image.num h, fun h => by rw [h]⟩

private theorem testYes {P : Prop} :
    judged P = Image.node (.bool true) [] ↔ P := judgedYes

private theorem testNo {P : Prop} :
    judged P = Image.node (.bool false) [] ↔ ¬P := by simp [judged,Image.bool]

private theorem replaced (xs : List Image) (i : Int) (x : Image) :
    (replace xs i x).length = xs.length := by
  unfold replace
  split <;> simp

private theorem atIndex (d : Image) (xs : List Image) (i : Int) (x : Image)
    (lo : 0 ≤ i) (hi : i < xs.length) : nth d (replace xs i x) i = x := by
  simp [nth,replace,lo,show i.toNat < xs.length by omega]

private theorem away (d : Image) (xs : List Image) (i j : Int) (x : Image)
    (lo : 0 ≤ i) (pos : 0 ≤ j) (ne : i ≠ j) :
    nth d (replace xs i x) j = nth d xs j := by
  simp [nth,replace,lo,pos,List.getElem?_set_ne (show i.toNat ≠ j.toNat by omega)]

private theorem carried {p : Schema.Program} (i : Int) {xs ys : List Image} {x : Image}
    (lo : 0 ≤ i) (hi : i < xs.length)
    (kept : ∀ d : Image, Fit p false mint d → i ≤ d.num → d.num < xs.length →
      nth (default p u8) ys d.num = nth (default p u8) (replace xs i x) d.num) :
    nth (default p u8) ys i = x := by
  exact (kept (.int i) .math (Int.le_refl i) hi).trans (atIndex _ _ _ _ lo hi)

attribute [local simp] intEq testYes testNo replaced v b Valuation.with numeric Term.valApp

def literalBound (i n : Int) (inside : 0 ≤ i ∧ i ≤ n) : Recipe :=
  ⟨false,[
    .bin .and (.bin .lt (v 1 usize) (.len (v 0 byteSlice))) (.bin .lt (v 1 usize) (.int 8)),
    .bin .eq (.len (v 3 byteSlice)) (.len (v 0 byteSlice)),
    .bin .eq (v 1 usize) (.int n)],
   .bin .and (.bin .le (.int 0) (.int i)) (.bin .lt (.int i) (.len (v 3 byteSlice))), by
    intro _ p ρ _ _ hs
    simp only [givenCons,givenNil,and_true] at hs
    obtain ⟨pre,size,index⟩ := hs
    simp at *
    simp_all <;> omega⟩

def r5_0 : Recipe :=
  ⟨false,[(.bin .eq (v 2 u8) (.bin .mod (.bin .add (v 0 u8) (v 1 u8)) (.int 256)))],
   (.bin .eq (v 2 u8) (.bin .mod (.bin .add (v 0 u8) (v 1 u8)) (.int 256))), by
    intro _ p ρ eqs fits hs
    simp only [givenCons,givenNil,and_true] at hs
    rcases hs with h2
    simp at *
    exact hs⟩

def r5_1 : Recipe :=
  ⟨false,[(.bin .eq (v 2 u8) (.bin .mod (.bin .add (v 0 u8) (v 1 u8)) (.int 256)))],
   (.bin .eq (v 2 u8) (.app 0 (.cons (v 0 u8) (.cons (v 1 u8) .nil)))), by
    intro _ p ρ eqs fits hs
    simp only [givenCons,givenNil,and_true] at hs
    rcases hs with h2
    simp at *
    rw [hs,eqs.add]; rfl⟩

def r6_0 : Recipe :=
  ⟨false,[(.bin .and (.bin .le (.int 0) (v 1 usize)) (.bin .le (v 1 usize) (.int 18446744073709551615))),
    (.bin .and (.bin .lt (v 1 usize) (.len (v 0 byteSlice))) (.bin .lt (v 1 usize) (.int 8))),
    (.bin .eq (.len (v 3 byteSlice)) (.len (v 0 byteSlice)))],
   (.bin .and (.bin .le (.int 0) (.int 0)) (.bin .lt (.int 0) (.len (v 3 byteSlice)))), by
    intro _ p ρ eqs fits hs
    simp only [givenCons,givenNil,and_true] at hs
    obtain ⟨h1,h2,h5⟩ := hs
    simp at *
    omega⟩

def r6_1 : Recipe :=
  ⟨false,[(.bin .and (.bin .le (.int 0) (v 1 usize)) (.bin .le (v 1 usize) (.int 18446744073709551615))),
    (.bin .and (.bin .lt (v 1 usize) (.len (v 0 byteSlice))) (.bin .lt (v 1 usize) (.int 8)))],
   (.bin .and (.bin .le (.int 0) (.int 0)) (.bin .lt (.int 0) (.len (v 0 byteSlice)))), by
    intro _ p ρ eqs fits hs
    simp only [givenCons,givenNil,and_true] at hs
    obtain ⟨h1,h2⟩ := hs
    simp at *
    omega⟩

def r6_2 : Recipe :=
  ⟨false,[(.bin .and (.bin .le (.int 0) (v 1 usize)) (.bin .le (v 1 usize) (.int 18446744073709551615))),
    (.bin .and (.bin .lt (v 1 usize) (.len (v 0 byteSlice))) (.bin .lt (v 1 usize) (.int 8)))],
   (.bin .and (.bin .and (.bin .le (.int 0) (v 1 usize)) (.bin .lt (v 1 usize) (.len (v 0 byteSlice)))) (.bin .lt
      (v 1 usize) (.int 8))), by
    intro _ p ρ eqs fits hs
    simp only [givenCons,givenNil,and_true] at hs
    obtain ⟨h1,h2⟩ := hs
    simp at *
    omega⟩

def r6_3 : Recipe :=
  ⟨false,[(.bin .and (.bin .le (.int 0) (v 1 usize)) (.bin .le (v 1 usize) (.int 18446744073709551615))),
    (.bin .and (.bin .le (.bin .add (v 1 usize) (.int 1)) (v 4 mint)) (.bin .lt (v 4 mint) (.len (v 3 byteSlice))))],
   (.bin .and (.bin .le (.int 0) (v 4 mint)) (.bin .lt (v 4 mint) (.len (v 3 byteSlice)))), by
    intro _ p ρ eqs fits hs
    simp only [givenCons,givenNil,and_true] at hs
    obtain ⟨h1,h9⟩ := hs
    simp at *
    omega⟩

def r6_4 : Recipe :=
  ⟨false,[(.bin .and (.bin .le (.int 0) (v 1 usize)) (.bin .le (v 1 usize) (.int 18446744073709551615))),
    (.bin .eq (.len (v 3 byteSlice)) (.len (v 0 byteSlice))),
    (.bin .and (.bin .le (.bin .add (v 1 usize) (.int 1)) (v 4 mint)) (.bin .lt (v 4 mint) (.len (v 3 byteSlice))))],
   (.bin .and (.bin .le (.int 0) (v 4 mint)) (.bin .lt (v 4 mint) (.len (v 0 byteSlice)))), by
    intro _ p ρ eqs fits hs
    simp only [givenCons,givenNil,and_true] at hs
    obtain ⟨h1,h5,h9⟩ := hs
    simp at *
    omega⟩

def r6_33 : Recipe :=
  ⟨false,[(.bin .and (.bin .lt (v 1 usize) (.len (v 0 byteSlice))) (.bin .lt (v 1 usize) (.int 8)))],
   (.bin .lt (v 1 usize) (.len (v 0 byteSlice))), by
    intro _ p ρ eqs fits hs
    simp only [givenCons,givenNil,and_true] at hs
    rcases hs with h2
    simp at *
    exact hs.1⟩

def r6_35 : Recipe :=
  ⟨false,[(.bin .and (.bin .le (.int 0) (v 1 usize)) (.bin .le (v 1 usize) (.int 18446744073709551615))),
    (.bin .and (.bin .lt (v 1 usize) (.len (v 0 byteSlice))) (.bin .lt (v 1 usize) (.int 8)))],
   (.bin .and (.bin .le (.int 0) (v 1 usize)) (.bin .le (v 1 usize) (.int 255))), by
    intro _ p ρ eqs fits hs
    simp only [givenCons,givenNil,and_true] at hs
    obtain ⟨h1,h2⟩ := hs
    simp at *
    omega⟩

def r6_36 : Recipe :=
  ⟨false,[(.bin .and (.bin .le (.int 0) (v 1 usize)) (.bin .le (v 1 usize) (.int 18446744073709551615))),
    (.bin .and (.bin .lt (v 1 usize) (.len (v 0 byteSlice))) (.bin .lt (v 1 usize) (.int 8))),
    (.bin .eq (v 7 byteSlice) (.set false (v 0 byteSlice) (v 4 usize) (v 6 u8)))],
   (.bin .lt (.int 0) (.len (v 7 byteSlice))), by
    intro _ p ρ eqs fits hs
    simp only [givenCons,givenNil,and_true] at hs
    obtain ⟨h1,h2,h15⟩ := hs
    simp at *
    simp_all <;> omega⟩

def r6_37 : Recipe :=
  ⟨true,[(.bin .and (.bin .le (.int 0) (v 1 usize)) (.bin .le (v 1 usize) (.int 18446744073709551615))),
    (.bin .eq (v 8 bool) (.test false (.bin .eq (v 1 usize) (.int 0)))),
    (.bin .eq (v 8 bool) Term.no)],
   (.bin .and (.bin .le (.int 0) (.bin .sub (v 1 usize) (.int 1))) (.bin .le (.bin .sub (v 1 usize) (.int 1)) (.int
      18446744073709551615))), by
    intro _ p ρ eqs fits hs
    simp only [givenCons,givenNil,and_true] at hs
    obtain ⟨h1,h17,h18⟩ := hs
    simp at *
    obtain ⟨n,idx⟩ := fits rfl
    rw [h17] at h18
    have ne := testNo.mp h18
    simp [idx] at h1 ne ⊢
    omega⟩

def r6_38 : Recipe :=
  ⟨false,[(.bin .and (.bin .lt (v 1 usize) (.len (v 0 byteSlice))) (.bin .lt (v 1 usize) (.int 8))),
    (.bin .eq (v 7 byteSlice) (.set false (v 0 byteSlice) (v 4 usize) (v 6 u8))),
    (.bin .eq (v 12 usize) (.bin .sub (v 1 usize) (.int 1)))],
   (.bin .and (.bin .lt (v 12 usize) (.len (v 7 byteSlice))) (.bin .lt (v 12 usize) (.int 8))), by
    intro _ p ρ eqs fits hs
    simp only [givenCons,givenNil,and_true] at hs
    obtain ⟨h2,h15,h19⟩ := hs
    simp at *
    simp_all <;> omega⟩

def r6_39 : Recipe :=
  ⟨false,[(.bin .and (.bin .le (.int 0) (v 1 usize)) (.bin .le (v 1 usize) (.int 18446744073709551615))),
    (.bin .eq (v 12 usize) (.bin .sub (v 1 usize) (.int 1)))],
   (.bin .and (.bin .le (.int 0) (v 1 usize)) (.bin .lt (v 12 usize) (v 1 usize))), by
    intro _ p ρ eqs fits hs
    simp only [givenCons,givenNil,and_true] at hs
    obtain ⟨h1,h19⟩ := hs
    simp at *
    simp_all <;> omega⟩

def r6_40 : Recipe :=
  ⟨false,[(.bin .and (.bin .lt (v 1 usize) (.len (v 0 byteSlice))) (.bin .lt (v 1 usize) (.int 8))),
    (.bin .eq (v 7 byteSlice) (.set false (v 0 byteSlice) (v 4 usize) (v 6 u8))),
    (.bin .eq (.len (v 14 byteSlice)) (.len (v 7 byteSlice))),
    (.bin .eq (v 15 byteSlice) (v 14 byteSlice))],
   (.bin .lt (v 1 usize) (.len (v 15 byteSlice))), by
    intro _ p ρ eqs fits hs
    simp only [givenCons,givenNil,and_true] at hs
    obtain ⟨h2,h15,h23,h35⟩ := hs
    simp at *
    simp_all <;> omega⟩

def r6_41 : Recipe :=
  ⟨false,[(.bin .and (.bin .lt (v 1 usize) (.len (v 0 byteSlice))) (.bin .lt (v 1 usize) (.int 8))),
    (.bin .eq (v 4 usize) (v 1 usize)),
    (.bin .eq (v 5 u8) (v 1 usize)),
    (.bin .eq (v 6 u8) (.bin .mod (.bin .add (v 5 u8) (.int 1)) (.int 256))),
    (.bin .eq (v 7 byteSlice) (.set false (v 0 byteSlice) (v 4 usize) (v 6 u8))),
    (.bin .eq (v 8 bool) (.test false (.bin .eq (v 1 usize) (.int 0)))),
    (.bin .imp (.bin .eq (v 8 bool) Term.no) (.bin .eq (.get u8 (v 14 byteSlice) (.int 0)) (.int 1))),
    (.bin .imp (.bin .eq (v 8 bool) Term.no) (.bin .eq (v 15 byteSlice) (v 14 byteSlice))),
    (.bin .imp (.bin .eq (v 8 bool) Term.yes) (.bin .eq (v 25 byteSlice) (v 7 byteSlice))),
    (.bin .imp (.bin .eq (v 8 bool) Term.no) (.bin .eq (v 25 byteSlice) (v 15 byteSlice)))],
   (.bin .eq (.get u8 (v 25 byteSlice) (.int 0)) (.int 1)), by
    intro _ p ρ eqs fits hs
    simp only [givenCons,givenNil,and_true] at hs
    obtain ⟨h2,h8,h11,h13,h15,h17,h31,h42,h61,h62⟩ := hs
    simp at *
    by_cases z : ρ (.free 1 usize) = .int 0
    · simp_all
      exact atIndex _ _ _ _ (by decide) (by omega)
    · simp_all⟩

def r6_42 : Recipe :=
  ⟨false,[(.bin .and (.bin .lt (v 1 usize) (.len (v 0 byteSlice))) (.bin .lt (v 1 usize) (.int 8))),
    (.bin .eq (v 2 usize) (v 1 usize)),
    (.bin .eq (v 3 u8) (.get u8 (v 0 byteSlice) (v 2 usize))),
    (.bin .eq (v 4 usize) (v 1 usize)),
    (.bin .eq (v 5 u8) (v 1 usize)),
    (.bin .eq (v 6 u8) (.bin .mod (.bin .add (v 5 u8) (.int 1)) (.int 256))),
    (.bin .eq (v 7 byteSlice) (.set false (v 0 byteSlice) (v 4 usize) (v 6 u8))),
    (.bin .eq (v 8 bool) (.test false (.bin .eq (v 1 usize) (.int 0)))),
    (.bin .imp (.bin .eq (v 8 bool) Term.yes) (.bin .eq (v 9 usize) (.int 0))),
    (.bin .imp (.bin .eq (v 8 bool) Term.yes) (.bin .eq (v 10 u8) (.get u8 (v 7 byteSlice) (v 9 usize)))),
    (.bin .imp (.bin .eq (v 8 bool) Term.yes) (.bin .eq (v 11 u8) (.bin .mod (.bin .add (v 3 u8) (v 10 u8)) (.int
      256)))),
    (.bin .imp (.bin .eq (v 8 bool) Term.yes) (.bin .eq (v 26 u8) (v 11 u8)))],
   (.bin .imp (.bin .eq (v 1 usize) (.int 0)) (.bin .eq (v 26 u8) (.bin .mod (.bin .add (.get u8 (v 0 byteSlice)
      (.int 0)) (.int 1)) (.int 256)))), by
    intro _ p ρ eqs fits hs
    simp only [givenCons,givenNil,and_true] at hs
    obtain ⟨h2,h3,h6,h8,h11,h13,h15,h17,h19,h22,h24,h63⟩ := hs
    simp at *
    intro z
    simp_all
    rw [atIndex _ _ _ _ (by decide) (by omega)]
    rfl⟩

def r6_43 : Recipe :=
  ⟨false,[(.bin .and (.bin .le (.int 0) (v 1 usize)) (.bin .le (v 1 usize) (.int 18446744073709551615))),
    (.bin .and (.bin .lt (v 1 usize) (.len (v 0 byteSlice))) (.bin .lt (v 1 usize) (.int 8))),
    (.bin .eq (v 2 usize) (v 1 usize)),
    (.bin .eq (v 3 u8) (.get u8 (v 0 byteSlice) (v 2 usize))),
    (.bin .eq (v 4 usize) (v 1 usize)),
    (.bin .eq (v 5 u8) (v 1 usize)),
    (.bin .eq (v 6 u8) (.bin .mod (.bin .add (v 5 u8) (.int 1)) (.int 256))),
    (.bin .eq (v 7 byteSlice) (.set false (v 0 byteSlice) (v 4 usize) (v 6 u8))),
    (.bin .eq (v 8 bool) (.test false (.bin .eq (v 1 usize) (.int 0)))),
    (.bin .imp (.bin .eq (v 8 bool) Term.yes) (.bin .eq (v 9 usize) (.int 0))),
    (.bin .imp (.bin .eq (v 8 bool) Term.yes) (.bin .eq (v 10 u8) (.get u8 (v 7 byteSlice) (v 9 usize)))),
    (.bin .imp (.bin .eq (v 8 bool) Term.yes) (.bin .eq (v 11 u8) (.bin .mod (.bin .add (v 3 u8) (v 10 u8)) (.int
      256)))),
    (.bin .imp (.bin .eq (v 8 bool) Term.no) (.bin .eq (v 12 usize) (.bin .sub (v 1 usize) (.int 1)))),
    (.bin .imp (.bin .eq (v 8 bool) Term.no) (.bin .eq (.len (v 14 byteSlice)) (.len (v 7 byteSlice)))),
    (.bin .imp (.bin .eq (v 8 bool) Term.no) (.bin .eq (v 13 u8) (.app 1 (.cons (v 7 byteSlice) (.cons (v 12 usize)
      .nil))))),
    (.bin .imp (.bin .eq (v 8 bool) Term.no) (.all 1 mint (.bin .imp (.bin .and (.bin .le (.bin .add (v 12 usize)
      (.int 1)) (b 1)) (.bin .lt (b 1) (.len (v 14 byteSlice)))) (.bin .eq (.get u8 (v 14 byteSlice) (b 1)) (.get
      u8 (v 7 byteSlice) (b 1)))))),
    (.bin .imp (.bin .eq (v 8 bool) Term.no) (.bin .eq (v 15 byteSlice) (v 14 byteSlice))),
    (.bin .imp (.bin .eq (v 8 bool) Term.no) (.bin .eq (v 16 u8) (v 13 u8))),
    (.bin .imp (.bin .eq (v 8 bool) Term.no) (.bin .eq (v 17 u8) (v 16 u8))),
    (.bin .imp (.bin .eq (v 8 bool) Term.no) (.bin .eq (v 18 u8) (.app 0 (.cons (v 3 u8) (.cons (v 17 u8) .nil))))),
    (.bin .imp (.bin .eq (v 8 bool) Term.no) (.bin .eq (v 19 u8) (v 18 u8))),
    (.bin .imp (.bin .eq (v 8 bool) Term.no) (.bin .eq (v 20 usize) (v 1 usize))),
    (.bin .imp (.bin .eq (v 8 bool) Term.no) (.bin .eq (v 21 u8) (.get u8 (v 15 byteSlice) (v 20 usize)))),
    (.bin .imp (.bin .eq (v 8 bool) Term.no) (.bin .eq (v 22 u8) (.app 0 (.cons (v 19 u8) (.cons (v 21 u8) .nil))))),
    (.bin .imp (.bin .eq (v 8 bool) Term.no) (.bin .eq (v 23 u8) (v 22 u8))),
    (.bin .imp (.bin .eq (v 8 bool) Term.no) (.bin .eq (v 24 u8) (v 23 u8))),
    (.bin .imp (.bin .eq (v 8 bool) Term.yes) (.bin .eq (v 26 u8) (v 11 u8))),
    (.bin .imp (.bin .eq (v 8 bool) Term.no) (.bin .eq (v 26 u8) (v 24 u8)))],
   (.bin .eq (v 26 u8) (.app 1 (.cons (v 0 byteSlice) (.cons (v 1 usize) .nil)))), by
    intro _ p ρ eqs fits hs
    simp only [givenCons,givenNil,and_true] at hs
    obtain
      ⟨h1,h2,h3,h6,h8,h11,h13,h15,h17,h19,h22,h24,h26,h30,h33,h34,h42,h43,h44,h48,h49,h50,h53,h57,h58,h59,h63,h64⟩
      := hs
    simp at *
    by_cases z : ρ (.free 1 usize) = .int 0
    · simp_all
      rw [atIndex _ _ _ _ (by decide) (by omega),eqs.base]
      rfl
    · simp_all
      have cur := carried _ h1.1 h2.1 h34
      rw [cur,eqs.step _ _ z]
      rfl⟩

def r6_44 : Recipe :=
  ⟨false,[(.bin .and (.bin .le (.int 0) (v 1 usize)) (.bin .le (v 1 usize) (.int 18446744073709551615))),
    (.bin .eq (v 4 usize) (v 1 usize)),
    (.bin .eq (v 7 byteSlice) (.set false (v 0 byteSlice) (v 4 usize) (v 6 u8))),
    (.bin .eq (v 8 bool) (.test false (.bin .eq (v 1 usize) (.int 0)))),
    (.bin .imp (.bin .eq (v 8 bool) Term.no) (.bin .eq (v 12 usize) (.bin .sub (v 1 usize) (.int 1)))),
    (.bin .imp (.bin .eq (v 8 bool) Term.no) (.bin .eq (.len (v 14 byteSlice)) (.len (v 7 byteSlice)))),
    (.bin .imp (.bin .eq (v 8 bool) Term.no) (.all 1 mint (.bin .imp (.bin .and (.bin .le (.bin .add (v 12 usize)
      (.int 1)) (b 1)) (.bin .lt (b 1) (.len (v 14 byteSlice)))) (.bin .eq (.get u8 (v 14 byteSlice) (b 1)) (.get
      u8 (v 7 byteSlice) (b 1)))))),
    (.bin .imp (.bin .eq (v 8 bool) Term.no) (.bin .eq (v 15 byteSlice) (v 14 byteSlice))),
    (.bin .imp (.bin .eq (v 8 bool) Term.yes) (.bin .eq (v 25 byteSlice) (v 7 byteSlice))),
    (.bin .imp (.bin .eq (v 8 bool) Term.no) (.bin .eq (v 25 byteSlice) (v 15 byteSlice)))],
   (.all 1 mint (.bin .imp (.bin .and (.bin .le (.bin .add (v 1 usize) (.int 1)) (b 1)) (.bin .lt (b 1) (.len (v 25
      byteSlice)))) (.bin .eq (.get u8 (v 25 byteSlice) (b 1)) (.get u8 (v 0 byteSlice) (b 1))))), by
    intro _ p ρ eqs fits hs
    simp only [givenCons,givenNil,and_true] at hs
    obtain ⟨h1,h8,h15,h17,h26,h30,h34,h42,h61,h62⟩ := hs
    simp at *
    by_cases z : ρ (.free 1 usize) = .int 0
    · simp_all
      intro d _ lo _
      exact away _ _ _ _ _ (by decide) (by omega) (by omega)
    · simp_all
      intro d fit lo hi
      rw [h34 d fit (by omega) hi]
      exact away _ _ _ _ _ h1.1 (by omega) (by omega)⟩

def r6_45 : Recipe :=
  ⟨false,[(.bin .and (.bin .lt (v 1 usize) (.len (v 0 byteSlice))) (.bin .lt (v 1 usize) (.int 8))),
    (.bin .eq (v 4 usize) (v 1 usize)),
    (.bin .eq (v 5 u8) (v 1 usize)),
    (.bin .eq (v 6 u8) (.bin .mod (.bin .add (v 5 u8) (.int 1)) (.int 256))),
    (.bin .eq (v 7 byteSlice) (.set false (v 0 byteSlice) (v 4 usize) (v 6 u8))),
    (.bin .eq (v 8 bool) (.test false (.bin .eq (v 1 usize) (.int 0)))),
    (.bin .imp (.bin .eq (v 8 bool) Term.no) (.bin .eq (v 12 usize) (.bin .sub (v 1 usize) (.int 1)))),
    (.bin .imp (.bin .eq (v 8 bool) Term.no) (.bin .eq (.len (v 14 byteSlice)) (.len (v 7 byteSlice)))),
    (.bin .imp (.bin .eq (v 8 bool) Term.no) (.all 1 mint (.bin .imp (.bin .and (.bin .le (.bin .add (v 12 usize)
      (.int 1)) (b 1)) (.bin .lt (b 1) (.len (v 14 byteSlice)))) (.bin .eq (.get u8 (v 14 byteSlice) (b 1)) (.get
      u8 (v 7 byteSlice) (b 1)))))),
    (.bin .imp (.bin .eq (v 8 bool) Term.no) (.bin .eq (v 15 byteSlice) (v 14 byteSlice))),
    (.bin .imp (.bin .eq (v 8 bool) Term.no) (.bin .eq (v 25 byteSlice) (v 15 byteSlice)))],
   (.bin .imp (.bin .eq (v 1 usize) (.int 1)) (.bin .eq (.get u8 (v 25 byteSlice) (.int 1)) (.int 2))), by
    intro _ p ρ eqs fits hs
    simp only [givenCons,givenNil,and_true] at hs
    obtain ⟨h2,h8,h11,h13,h15,h17,h26,h30,h34,h42,h62⟩ := hs
    simp at *
    intro z
    simp_all
    exact carried 1 (by decide) h2 h34⟩

def r6_46 : Recipe :=
  ⟨false,[(.bin .and (.bin .lt (v 1 usize) (.len (v 0 byteSlice))) (.bin .lt (v 1 usize) (.int 8))),
    (.bin .eq (v 4 usize) (v 1 usize)),
    (.bin .eq (v 5 u8) (v 1 usize)),
    (.bin .eq (v 6 u8) (.bin .mod (.bin .add (v 5 u8) (.int 1)) (.int 256))),
    (.bin .eq (v 7 byteSlice) (.set false (v 0 byteSlice) (v 4 usize) (v 6 u8))),
    (.bin .eq (v 8 bool) (.test false (.bin .eq (v 1 usize) (.int 0)))),
    (.bin .imp (.bin .eq (v 8 bool) Term.no) (.bin .eq (v 12 usize) (.bin .sub (v 1 usize) (.int 1)))),
    (.bin .imp (.bin .eq (v 8 bool) Term.no) (.bin .eq (.len (v 14 byteSlice)) (.len (v 7 byteSlice)))),
    (.bin .imp (.bin .eq (v 8 bool) Term.no) (.all 1 mint (.bin .imp (.bin .and (.bin .le (.bin .add (v 12 usize)
      (.int 1)) (b 1)) (.bin .lt (b 1) (.len (v 14 byteSlice)))) (.bin .eq (.get u8 (v 14 byteSlice) (b 1)) (.get
      u8 (v 7 byteSlice) (b 1)))))),
    (.bin .imp (.bin .eq (v 8 bool) Term.no) (.bin .imp (.bin .eq (v 12 usize) (.int 1)) (.bin .eq (.get u8 (v 14
      byteSlice) (.int 1)) (.int 2)))),
    (.bin .imp (.bin .eq (v 8 bool) Term.no) (.bin .eq (v 15 byteSlice) (v 14 byteSlice))),
    (.bin .imp (.bin .eq (v 8 bool) Term.no) (.bin .eq (v 25 byteSlice) (v 15 byteSlice)))],
   (.bin .imp (.bin .eq (v 1 usize) (.int 2)) (.bin .and (.bin .eq (.get u8 (v 25 byteSlice) (.int 1)) (.int 2))
      (.bin .eq (.get u8 (v 25 byteSlice) (.int 2)) (.int 3)))), by
    intro _ p ρ eqs fits hs
    simp only [givenCons,givenNil,and_true] at hs
    obtain ⟨h2,h8,h11,h13,h15,h17,h26,h30,h34,h35,h42,h62⟩ := hs
    simp at *
    intro z
    simp_all
    exact carried 2 (by decide) h2 h34⟩

def r6_47 : Recipe :=
  ⟨false,[(.bin .and (.bin .lt (v 1 usize) (.len (v 0 byteSlice))) (.bin .lt (v 1 usize) (.int 8))),
    (.bin .eq (v 4 usize) (v 1 usize)),
    (.bin .eq (v 5 u8) (v 1 usize)),
    (.bin .eq (v 6 u8) (.bin .mod (.bin .add (v 5 u8) (.int 1)) (.int 256))),
    (.bin .eq (v 7 byteSlice) (.set false (v 0 byteSlice) (v 4 usize) (v 6 u8))),
    (.bin .eq (v 8 bool) (.test false (.bin .eq (v 1 usize) (.int 0)))),
    (.bin .imp (.bin .eq (v 8 bool) Term.no) (.bin .eq (v 12 usize) (.bin .sub (v 1 usize) (.int 1)))),
    (.bin .imp (.bin .eq (v 8 bool) Term.no) (.bin .eq (.len (v 14 byteSlice)) (.len (v 7 byteSlice)))),
    (.bin .imp (.bin .eq (v 8 bool) Term.no) (.all 1 mint (.bin .imp (.bin .and (.bin .le (.bin .add (v 12 usize)
      (.int 1)) (b 1)) (.bin .lt (b 1) (.len (v 14 byteSlice)))) (.bin .eq (.get u8 (v 14 byteSlice) (b 1)) (.get
      u8 (v 7 byteSlice) (b 1)))))),
    (.bin .imp (.bin .eq (v 8 bool) Term.no) (.bin .imp (.bin .eq (v 12 usize) (.int 2)) (.bin .and (.bin .eq (.get
      u8 (v 14 byteSlice) (.int 1)) (.int 2)) (.bin .eq (.get u8 (v 14 byteSlice) (.int 2)) (.int 3))))),
    (.bin .imp (.bin .eq (v 8 bool) Term.no) (.bin .eq (v 15 byteSlice) (v 14 byteSlice))),
    (.bin .imp (.bin .eq (v 8 bool) Term.no) (.bin .eq (v 25 byteSlice) (v 15 byteSlice)))],
   (.bin .imp (.bin .eq (v 1 usize) (.int 3)) (.bin .and (.bin .and (.bin .eq (.get u8 (v 25 byteSlice) (.int 1))
      (.int 2)) (.bin .eq (.get u8 (v 25 byteSlice) (.int 2)) (.int 3))) (.bin .eq (.get u8 (v 25 byteSlice) (.int
      3)) (.int 4)))), by
    intro _ p ρ eqs fits hs
    simp only [givenCons,givenNil,and_true] at hs
    obtain ⟨h2,h8,h11,h13,h15,h17,h26,h30,h34,h36,h42,h62⟩ := hs
    simp at *
    intro z
    simp_all
    exact carried 3 (by decide) h2 h34⟩

def r6_48 : Recipe :=
  ⟨false,[(.bin .and (.bin .lt (v 1 usize) (.len (v 0 byteSlice))) (.bin .lt (v 1 usize) (.int 8))),
    (.bin .eq (v 4 usize) (v 1 usize)),
    (.bin .eq (v 5 u8) (v 1 usize)),
    (.bin .eq (v 6 u8) (.bin .mod (.bin .add (v 5 u8) (.int 1)) (.int 256))),
    (.bin .eq (v 7 byteSlice) (.set false (v 0 byteSlice) (v 4 usize) (v 6 u8))),
    (.bin .eq (v 8 bool) (.test false (.bin .eq (v 1 usize) (.int 0)))),
    (.bin .imp (.bin .eq (v 8 bool) Term.no) (.bin .eq (v 12 usize) (.bin .sub (v 1 usize) (.int 1)))),
    (.bin .imp (.bin .eq (v 8 bool) Term.no) (.bin .eq (.len (v 14 byteSlice)) (.len (v 7 byteSlice)))),
    (.bin .imp (.bin .eq (v 8 bool) Term.no) (.all 1 mint (.bin .imp (.bin .and (.bin .le (.bin .add (v 12 usize)
      (.int 1)) (b 1)) (.bin .lt (b 1) (.len (v 14 byteSlice)))) (.bin .eq (.get u8 (v 14 byteSlice) (b 1)) (.get
      u8 (v 7 byteSlice) (b 1)))))),
    (.bin .imp (.bin .eq (v 8 bool) Term.no) (.bin .imp (.bin .eq (v 12 usize) (.int 3)) (.bin .and (.bin .and
      (.bin .eq (.get u8 (v 14 byteSlice) (.int 1)) (.int 2)) (.bin .eq (.get u8 (v 14 byteSlice) (.int 2)) (.int
      3))) (.bin .eq (.get u8 (v 14 byteSlice) (.int 3)) (.int 4))))),
    (.bin .imp (.bin .eq (v 8 bool) Term.no) (.bin .eq (v 15 byteSlice) (v 14 byteSlice))),
    (.bin .imp (.bin .eq (v 8 bool) Term.no) (.bin .eq (v 25 byteSlice) (v 15 byteSlice)))],
   (.bin .imp (.bin .eq (v 1 usize) (.int 4)) (.bin .and (.bin .and (.bin .and (.bin .eq (.get u8 (v 25 byteSlice)
      (.int 1)) (.int 2)) (.bin .eq (.get u8 (v 25 byteSlice) (.int 2)) (.int 3))) (.bin .eq (.get u8 (v 25
      byteSlice) (.int 3)) (.int 4))) (.bin .eq (.get u8 (v 25 byteSlice) (.int 4)) (.int 5)))), by
    intro _ p ρ eqs fits hs
    simp only [givenCons,givenNil,and_true] at hs
    obtain ⟨h2,h8,h11,h13,h15,h17,h26,h30,h34,h37,h42,h62⟩ := hs
    simp at *
    intro z
    simp_all
    exact carried 4 (by decide) h2 h34⟩

def r6_49 : Recipe :=
  ⟨false,[(.bin .and (.bin .lt (v 1 usize) (.len (v 0 byteSlice))) (.bin .lt (v 1 usize) (.int 8))),
    (.bin .eq (v 4 usize) (v 1 usize)),
    (.bin .eq (v 5 u8) (v 1 usize)),
    (.bin .eq (v 6 u8) (.bin .mod (.bin .add (v 5 u8) (.int 1)) (.int 256))),
    (.bin .eq (v 7 byteSlice) (.set false (v 0 byteSlice) (v 4 usize) (v 6 u8))),
    (.bin .eq (v 8 bool) (.test false (.bin .eq (v 1 usize) (.int 0)))),
    (.bin .imp (.bin .eq (v 8 bool) Term.no) (.bin .eq (v 12 usize) (.bin .sub (v 1 usize) (.int 1)))),
    (.bin .imp (.bin .eq (v 8 bool) Term.no) (.bin .eq (.len (v 14 byteSlice)) (.len (v 7 byteSlice)))),
    (.bin .imp (.bin .eq (v 8 bool) Term.no) (.all 1 mint (.bin .imp (.bin .and (.bin .le (.bin .add (v 12 usize)
      (.int 1)) (b 1)) (.bin .lt (b 1) (.len (v 14 byteSlice)))) (.bin .eq (.get u8 (v 14 byteSlice) (b 1)) (.get
      u8 (v 7 byteSlice) (b 1)))))),
    (.bin .imp (.bin .eq (v 8 bool) Term.no) (.bin .imp (.bin .eq (v 12 usize) (.int 4)) (.bin .and (.bin .and
      (.bin .and (.bin .eq (.get u8 (v 14 byteSlice) (.int 1)) (.int 2)) (.bin .eq (.get u8 (v 14 byteSlice) (.int
      2)) (.int 3))) (.bin .eq (.get u8 (v 14 byteSlice) (.int 3)) (.int 4))) (.bin .eq (.get u8 (v 14 byteSlice)
      (.int 4)) (.int 5))))),
    (.bin .imp (.bin .eq (v 8 bool) Term.no) (.bin .eq (v 15 byteSlice) (v 14 byteSlice))),
    (.bin .imp (.bin .eq (v 8 bool) Term.no) (.bin .eq (v 25 byteSlice) (v 15 byteSlice)))],
   (.bin .imp (.bin .eq (v 1 usize) (.int 5)) (.bin .and (.bin .and (.bin .and (.bin .and (.bin .eq (.get u8 (v 25
      byteSlice) (.int 1)) (.int 2)) (.bin .eq (.get u8 (v 25 byteSlice) (.int 2)) (.int 3))) (.bin .eq (.get u8 (v
      25 byteSlice) (.int 3)) (.int 4))) (.bin .eq (.get u8 (v 25 byteSlice) (.int 4)) (.int 5))) (.bin .eq (.get
      u8 (v 25 byteSlice) (.int 5)) (.int 6)))), by
    intro _ p ρ eqs fits hs
    simp only [givenCons,givenNil,and_true] at hs
    obtain ⟨h2,h8,h11,h13,h15,h17,h26,h30,h34,h38,h42,h62⟩ := hs
    simp at *
    intro z
    simp_all
    exact carried 5 (by decide) h2 h34⟩

def r6_50 : Recipe :=
  ⟨false,[(.bin .and (.bin .lt (v 1 usize) (.len (v 0 byteSlice))) (.bin .lt (v 1 usize) (.int 8))),
    (.bin .eq (v 4 usize) (v 1 usize)),
    (.bin .eq (v 5 u8) (v 1 usize)),
    (.bin .eq (v 6 u8) (.bin .mod (.bin .add (v 5 u8) (.int 1)) (.int 256))),
    (.bin .eq (v 7 byteSlice) (.set false (v 0 byteSlice) (v 4 usize) (v 6 u8))),
    (.bin .eq (v 8 bool) (.test false (.bin .eq (v 1 usize) (.int 0)))),
    (.bin .imp (.bin .eq (v 8 bool) Term.no) (.bin .eq (v 12 usize) (.bin .sub (v 1 usize) (.int 1)))),
    (.bin .imp (.bin .eq (v 8 bool) Term.no) (.bin .eq (.len (v 14 byteSlice)) (.len (v 7 byteSlice)))),
    (.bin .imp (.bin .eq (v 8 bool) Term.no) (.all 1 mint (.bin .imp (.bin .and (.bin .le (.bin .add (v 12 usize)
      (.int 1)) (b 1)) (.bin .lt (b 1) (.len (v 14 byteSlice)))) (.bin .eq (.get u8 (v 14 byteSlice) (b 1)) (.get
      u8 (v 7 byteSlice) (b 1)))))),
    (.bin .imp (.bin .eq (v 8 bool) Term.no) (.bin .imp (.bin .eq (v 12 usize) (.int 5)) (.bin .and (.bin .and
      (.bin .and (.bin .and (.bin .eq (.get u8 (v 14 byteSlice) (.int 1)) (.int 2)) (.bin .eq (.get u8 (v 14
      byteSlice) (.int 2)) (.int 3))) (.bin .eq (.get u8 (v 14 byteSlice) (.int 3)) (.int 4))) (.bin .eq (.get u8
      (v 14 byteSlice) (.int 4)) (.int 5))) (.bin .eq (.get u8 (v 14 byteSlice) (.int 5)) (.int 6))))),
    (.bin .imp (.bin .eq (v 8 bool) Term.no) (.bin .eq (v 15 byteSlice) (v 14 byteSlice))),
    (.bin .imp (.bin .eq (v 8 bool) Term.no) (.bin .eq (v 25 byteSlice) (v 15 byteSlice)))],
   (.bin .imp (.bin .eq (v 1 usize) (.int 6)) (.bin .and (.bin .and (.bin .and (.bin .and (.bin .and (.bin .eq
      (.get u8 (v 25 byteSlice) (.int 1)) (.int 2)) (.bin .eq (.get u8 (v 25 byteSlice) (.int 2)) (.int 3))) (.bin
      .eq (.get u8 (v 25 byteSlice) (.int 3)) (.int 4))) (.bin .eq (.get u8 (v 25 byteSlice) (.int 4)) (.int 5)))
      (.bin .eq (.get u8 (v 25 byteSlice) (.int 5)) (.int 6))) (.bin .eq (.get u8 (v 25 byteSlice) (.int 6)) (.int
      7)))), by
    intro _ p ρ eqs fits hs
    simp only [givenCons,givenNil,and_true] at hs
    obtain ⟨h2,h8,h11,h13,h15,h17,h26,h30,h34,h39,h42,h62⟩ := hs
    simp at *
    intro z
    simp_all
    exact carried 6 (by decide) h2 h34⟩

def r6_51 : Recipe :=
  ⟨false,[(.bin .and (.bin .lt (v 1 usize) (.len (v 0 byteSlice))) (.bin .lt (v 1 usize) (.int 8))),
    (.bin .eq (v 4 usize) (v 1 usize)),
    (.bin .eq (v 5 u8) (v 1 usize)),
    (.bin .eq (v 6 u8) (.bin .mod (.bin .add (v 5 u8) (.int 1)) (.int 256))),
    (.bin .eq (v 7 byteSlice) (.set false (v 0 byteSlice) (v 4 usize) (v 6 u8))),
    (.bin .eq (v 8 bool) (.test false (.bin .eq (v 1 usize) (.int 0)))),
    (.bin .imp (.bin .eq (v 8 bool) Term.no) (.bin .eq (v 12 usize) (.bin .sub (v 1 usize) (.int 1)))),
    (.bin .imp (.bin .eq (v 8 bool) Term.no) (.bin .eq (.len (v 14 byteSlice)) (.len (v 7 byteSlice)))),
    (.bin .imp (.bin .eq (v 8 bool) Term.no) (.all 1 mint (.bin .imp (.bin .and (.bin .le (.bin .add (v 12 usize)
      (.int 1)) (b 1)) (.bin .lt (b 1) (.len (v 14 byteSlice)))) (.bin .eq (.get u8 (v 14 byteSlice) (b 1)) (.get
      u8 (v 7 byteSlice) (b 1)))))),
    (.bin .imp (.bin .eq (v 8 bool) Term.no) (.bin .imp (.bin .eq (v 12 usize) (.int 6)) (.bin .and (.bin .and
      (.bin .and (.bin .and (.bin .and (.bin .eq (.get u8 (v 14 byteSlice) (.int 1)) (.int 2)) (.bin .eq (.get u8
      (v 14 byteSlice) (.int 2)) (.int 3))) (.bin .eq (.get u8 (v 14 byteSlice) (.int 3)) (.int 4))) (.bin .eq
      (.get u8 (v 14 byteSlice) (.int 4)) (.int 5))) (.bin .eq (.get u8 (v 14 byteSlice) (.int 5)) (.int 6))) (.bin
      .eq (.get u8 (v 14 byteSlice) (.int 6)) (.int 7))))),
    (.bin .imp (.bin .eq (v 8 bool) Term.no) (.bin .eq (v 15 byteSlice) (v 14 byteSlice))),
    (.bin .imp (.bin .eq (v 8 bool) Term.no) (.bin .eq (v 25 byteSlice) (v 15 byteSlice)))],
   (.bin .imp (.bin .eq (v 1 usize) (.int 7)) (.bin .and (.bin .and (.bin .and (.bin .and (.bin .and (.bin .and
      (.bin .eq (.get u8 (v 25 byteSlice) (.int 1)) (.int 2)) (.bin .eq (.get u8 (v 25 byteSlice) (.int 2)) (.int
      3))) (.bin .eq (.get u8 (v 25 byteSlice) (.int 3)) (.int 4))) (.bin .eq (.get u8 (v 25 byteSlice) (.int 4))
      (.int 5))) (.bin .eq (.get u8 (v 25 byteSlice) (.int 5)) (.int 6))) (.bin .eq (.get u8 (v 25 byteSlice) (.int
      6)) (.int 7))) (.bin .eq (.get u8 (v 25 byteSlice) (.int 7)) (.int 8)))), by
    intro _ p ρ eqs fits hs
    simp only [givenCons,givenNil,and_true] at hs
    obtain ⟨h2,h8,h11,h13,h15,h17,h26,h30,h34,h40,h42,h62⟩ := hs
    simp at *
    intro z
    simp_all
    exact carried 7 (by decide) h2 h34⟩

def r7_0 : Recipe :=
  ⟨false,[],
   (.bin .and (.bin .lt (.int 7) (.len (.fill 8 (.int 0)))) (.bin .lt (.int 7) (.int 8))), by
    intro _ p ρ _ _ _
    simp⟩

def rows : List (List Recipe) :=
  [[],[],[],[],[],
   [r5_0,
    r5_1],
   [r6_0,
    r6_1,
    r6_2,
    r6_3,
    r6_4,
    literalBound 1 1 (by decide),
    literalBound 1 2 (by decide),
    literalBound 2 2 (by decide),
    literalBound 1 3 (by decide),
    literalBound 2 3 (by decide),
    literalBound 3 3 (by decide),
    literalBound 1 4 (by decide),
    literalBound 2 4 (by decide),
    literalBound 3 4 (by decide),
    literalBound 4 4 (by decide),
    literalBound 1 5 (by decide),
    literalBound 2 5 (by decide),
    literalBound 3 5 (by decide),
    literalBound 4 5 (by decide),
    literalBound 5 5 (by decide),
    literalBound 1 6 (by decide),
    literalBound 2 6 (by decide),
    literalBound 3 6 (by decide),
    literalBound 4 6 (by decide),
    literalBound 5 6 (by decide),
    literalBound 6 6 (by decide),
    literalBound 1 7 (by decide),
    literalBound 2 7 (by decide),
    literalBound 3 7 (by decide),
    literalBound 4 7 (by decide),
    literalBound 5 7 (by decide),
    literalBound 6 7 (by decide),
    literalBound 7 7 (by decide),
    r6_33,
    r6_33,
    r6_35,
    r6_36,
    r6_37,
    r6_38,
    r6_39,
    r6_40,
    r6_41,
    r6_42,
    r6_43,
    r6_44,
    r6_45,
    r6_46,
    r6_47,
    r6_48,
    r6_49,
    r6_50,
    r6_51],
   [r7_0]]

end Makoto.S1.Raw.Full.Goal.WorkspaceRows
