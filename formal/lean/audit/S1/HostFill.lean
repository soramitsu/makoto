import HostArrayRecipe

/-! Sufficient premises and checked claims for the hand-coded fill example.
    Argument names follow the regenerated free and bound term indices.
    The recipes are checked against the decoded program by ArrayRecipe.verify. -/
namespace Makoto.S1.Raw.Full.Goal.ArrayRecipe.Fill
open Schema
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

abbrev u32 := Schema.Ty.Int .U32
abbrev usize := Schema.Ty.Int .Usize
abbrev mint := Schema.Ty.MathInt
abbrev bool := Schema.Ty.Bool
abbrev array := Schema.Ty.Array u32
abbrev sliceTy := Schema.Ty.Slice u32
abbrev b (i : Nat) := Term.var (.bound i)
abbrev v (i : Nat) (ty : Schema.Ty) := Term.var (.free i ty)

private theorem intEq {a b : Int} : Image.int a = Image.int b ↔ a = b :=
  ⟨fun h => congrArg Image.num h, fun h => by rw [h]⟩

private theorem onTrue {x : Image} {P : Prop}
    (h : x = judged P) (yes : x = .bool true) : P := judgedYes.mp (h.symm.trans yes)

private theorem onFalse {x : Image} {P : Prop}
    (h : x = judged P) (no : x = .bool false) : ¬P := by
  intro p
  have eq : Image.bool false = Image.bool true := no.symm.trans (h.trans (judgedYes.mpr p))
  simp [Image.bool] at eq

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

attribute [local simp] intEq replaced v b Valuation.with numeric

def r5_0 : Recipe :=
  ⟨[(.bin .eq (v 1 usize) (.int 0))],
   (.bin .le (v 1 usize) (.len (v 0 sliceTy))), by
    intro _ p ρ hs
    simp only [givenCons,givenNil,and_true] at hs
    rcases hs with h1
    simp at *
    simp_all <;> omega⟩

def r5_1 : Recipe :=
  ⟨[(.bin .eq (v 5 usize) (v 2 usize)),
    (.bin .lt (v 5 usize) (.len (v 0 sliceTy))),
    (.bin .eq (v 8 usize) (v 2 usize)),
    (.bin .eq (v 9 usize) (.bin .add (v 8 usize) (.int 1))),
    (.bin .eq (v 10 usize) (v 9 usize))],
   (.bin .le (v 10 usize) (.len (v 0 sliceTy))), by
    intro _ p ρ hs
    simp only [givenCons,givenNil,and_true] at hs
    obtain ⟨h9,h11,h16,h18,h20⟩ := hs
    simp at *
    simp_all <;> omega⟩

def r5_2 : Recipe :=
  ⟨[(.bin .le (v 2 usize) (.len (v 0 sliceTy))),
    (.bin .eq (v 8 usize) (v 2 usize)),
    (.bin .eq (v 9 usize) (.bin .add (v 8 usize) (.int 1))),
    (.bin .eq (v 10 usize) (v 9 usize))],
   (.bin .and (.bin .le (.int 0) (.bin .sub (.len (v 0 sliceTy)) (v 2 usize))) (.bin .lt (.bin .sub (.len (v 0 sliceTy)) (v 10 usize)) (.bin .sub (.len (v 0 sliceTy)) (v 2 usize)))), by
    intro _ p ρ hs
    simp only [givenCons,givenNil,and_true] at hs
    obtain ⟨h4,h16,h18,h20⟩ := hs
    simp at *
    simp_all <;> omega⟩

def r5_3 : Recipe :=
  ⟨[(.bin .eq (v 3 usize) (.len (v 0 sliceTy))),
    (.bin .eq (v 4 bool) (.test false (.bin .lt (v 2 usize) (v 3 usize)))),
    (.bin .eq (v 4 bool) Term.yes)],
   (.bin .lt (v 2 usize) (.len (v 0 sliceTy))), by
    intro _ p ρ hs
    simp only [givenCons,givenNil,and_true] at hs
    obtain ⟨h5,h7,h8⟩ := hs
    simp at *
    have test := onTrue h7 h8
    simp_all <;> omega⟩

def r5_4 : Recipe :=
  ⟨[(.bin .and (.bin .le (.int 0) (v 6 u32)) (.bin .le (v 6 u32) (.int 4294967295)))],
   (.bin .and (.bin .le (.int 0) (v 6 u32)) (.bin .le (v 6 u32) (.int 18446744073709551615))), by
    intro _ p ρ hs
    simp only [givenCons,givenNil,and_true] at hs
    rcases hs with h13
    simp at *
    simp_all <;> omega⟩

def r5_5 : Recipe :=
  ⟨[(.bin .eq (v 3 usize) (.len (v 0 sliceTy))),
    (.bin .and (.bin .le (.int 0) (v 3 usize)) (.bin .le (v 3 usize) (.int 18446744073709551615))),
    (.bin .eq (v 5 usize) (v 2 usize)),
    (.bin .lt (v 5 usize) (.len (v 0 sliceTy))),
    (.bin .eq (v 8 usize) (v 2 usize)),
    (.bin .and (.bin .le (.int 0) (v 8 usize)) (.bin .le (v 8 usize) (.int 18446744073709551615)))],
   (.bin .and (.bin .le (.int 0) (.bin .add (v 8 usize) (.int 1))) (.bin .le (.bin .add (v 8 usize) (.int 1)) (.int 18446744073709551615))), by
    intro _ p ρ hs
    simp only [givenCons,givenNil,and_true] at hs
    obtain ⟨h5,h6,h9,h11,h16,h17⟩ := hs
    simp at *
    simp_all <;> omega⟩

def r6_0 : Recipe :=
  ⟨[(.bin .eq (v 0 (array 4)) (.fill 4 (.int 0)))],
   (.bin .and (.bin .le (.int 1) (.int 4)) (.bin .le (.int 4) (.len (v 0 (array 4))))), by
    intro _ p ρ hs
    simp only [givenCons,givenNil,and_true] at hs
    rcases hs with h0
    simp at *
    simp_all <;> omega⟩

def r6_1 : Recipe :=
  ⟨[],
   (.bin .and (.bin .le (.int 0) (.int 0)) (.bin .le (.int 0) (.len (v 2 (array 4))))), by
    intro _ p ρ _
    simp⟩

def r6_2 : Recipe :=
  ⟨[(.bin .eq (v 0 (array 4)) (.fill 4 (.int 0))),
    (.bin .eq (.len (v 1 sliceTy)) (.len (v 0 (array 4)))),
    (.bin .eq (v 2 (array 4)) (v 1 sliceTy)),
    (.bin .eq (.len (v 3 sliceTy)) (.len (v 2 (array 4)))),
    (.bin .eq (v 4 (array 4)) (v 3 sliceTy))],
   (.bin .and (.bin .le (.int 0) (.int 2)) (.bin .le (.int 2) (.len (v 4 (array 4))))), by
    intro _ p ρ hs
    simp only [givenCons,givenNil,and_true] at hs
    obtain ⟨h0,h3,h6,h8,h11⟩ := hs
    simp at *
    simp_all <;> omega⟩

def r7_0 : Recipe :=
  ⟨[(.bin .eq (v 0 (array 3)) (.node (array 3) .list (.cons (.int 1) (.cons (.int 2) (.cons (.int 3) .nil)))))],
   (.bin .and (.bin .le (.int 3) (.int 3)) (.bin .le (.int 3) (.len (v 0 (array 3))))), by
    intro _ p ρ hs
    simp only [givenCons,givenNil,and_true] at hs
    rcases hs with h0
    simp at *
    simp_all <;> omega⟩

def r7_1 : Recipe :=
  ⟨[(.bin .eq (v 0 (array 3)) (.node (array 3) .list (.cons (.int 1) (.cons (.int 2) (.cons (.int 3) .nil))))),
    (.bin .eq (.len (v 1 sliceTy)) (.len (v 0 (array 3)))),
    (.bin .eq (v 2 (array 3)) (v 1 sliceTy))],
   (.bin .and (.bin .le (.int 0) (.int 0)) (.bin .lt (.int 0) (.len (v 2 (array 3))))), by
    intro _ p ρ hs
    simp only [givenCons,givenNil,and_true] at hs
    obtain ⟨h0,h3,h6⟩ := hs
    simp at *
    simp_all <;> omega⟩

def r7_2 : Recipe :=
  ⟨[(.bin .eq (v 0 (array 3)) (.node (array 3) .list (.cons (.int 1) (.cons (.int 2) (.cons (.int 3) .nil))))),
    (.bin .eq (.len (v 1 sliceTy)) (.len (v 0 (array 3)))),
    (.bin .eq (v 2 (array 3)) (v 1 sliceTy))],
   (.bin .and (.bin .le (.int 0) (.int 1)) (.bin .lt (.int 1) (.len (v 2 (array 3))))), by
    intro _ p ρ hs
    simp only [givenCons,givenNil,and_true] at hs
    obtain ⟨h0,h3,h6⟩ := hs
    simp at *
    simp_all <;> omega⟩

def r7_3 : Recipe :=
  ⟨[(.bin .eq (v 0 (array 3)) (.node (array 3) .list (.cons (.int 1) (.cons (.int 2) (.cons (.int 3) .nil))))),
    (.bin .eq (.len (v 1 sliceTy)) (.len (v 0 (array 3)))),
    (.bin .eq (v 2 (array 3)) (v 1 sliceTy))],
   (.bin .and (.bin .le (.int 0) (.int 2)) (.bin .lt (.int 2) (.len (v 2 (array 3))))), by
    intro _ p ρ hs
    simp only [givenCons,givenNil,and_true] at hs
    obtain ⟨h0,h3,h6⟩ := hs
    simp at *
    simp_all <;> omega⟩

def r7_4 : Recipe :=
  ⟨[(.bin .eq (v 0 (array 3)) (.node (array 3) .list (.cons (.int 1) (.cons (.int 2) (.cons (.int 3) .nil))))),
    (.bin .eq (.len (v 1 sliceTy)) (.len (v 0 (array 3)))),
    (.all 9 mint (.bin .imp (.bin .and (.bin .le (.int 0) (b 9)) (.bin .lt (b 9) (.len (v 1 sliceTy)))) (.bin .imp (.bin .or (.bin .lt (b 9) (.int 3)) (.bin .le (.int 3) (b 9))) (.bin .eq (.get u32 (v 1 sliceTy) (b 9)) (.get u32 (v 0 (array 3)) (b 9)))))),
    (.bin .eq (v 2 (array 3)) (v 1 sliceTy))],
   (.bin .and (.bin .and (.bin .eq (.get u32 (v 2 (array 3)) (.int 0)) (.int 1)) (.bin .eq (.get u32 (v 2 (array 3)) (.int 1)) (.int 2))) (.bin .eq (.get u32 (v 2 (array 3)) (.int 2)) (.int 3))), by
    intro _ p ρ hs
    simp only [givenCons,givenNil,and_true] at hs
    obtain ⟨h0,h3,h5,h6⟩ := hs
    simp at *
    simp_all
    exact ⟨⟨h5 (.int 0) .math (by decide) (by decide),
      h5 (.int 1) .math (by decide) (by decide)⟩,
      h5 (.int 2) .math (by decide) (by decide)⟩⟩

def r8_0 : Recipe :=
  ⟨[(.bin .eq (v 0 (array 3)) (.node (array 3) .list (.cons (.int 1) (.cons (.int 2) (.cons (.int 3) .nil)))))],
   (.bin .and (.bin .le (.int 1) (.int 3)) (.bin .le (.int 3) (.len (v 0 (array 3))))), by
    intro _ p ρ hs
    simp only [givenCons,givenNil,and_true] at hs
    rcases hs with h0
    simp at *
    simp_all <;> omega⟩

def r8_4 : Recipe :=
  ⟨[(.bin .eq (v 0 (array 3)) (.node (array 3) .list (.cons (.int 1) (.cons (.int 2) (.cons (.int 3) .nil))))),
    (.bin .eq (.len (v 1 sliceTy)) (.len (v 0 (array 3)))),
    (.all 7 mint (.bin .imp (.bin .and (.bin .le (.int 1) (b 7)) (.bin .lt (b 7) (.int 3))) (.bin .eq (.get u32 (v 1 sliceTy) (b 7)) (.int 0)))),
    (.all 9 mint (.bin .imp (.bin .and (.bin .le (.int 0) (b 9)) (.bin .lt (b 9) (.len (v 1 sliceTy)))) (.bin .imp (.bin .or (.bin .lt (b 9) (.int 1)) (.bin .le (.int 3) (b 9))) (.bin .eq (.get u32 (v 1 sliceTy) (b 9)) (.get u32 (v 0 (array 3)) (b 9)))))),
    (.bin .eq (v 2 (array 3)) (v 1 sliceTy))],
   (.bin .and (.bin .and (.bin .eq (.get u32 (v 2 (array 3)) (.int 0)) (.int 1)) (.bin .eq (.get u32 (v 2 (array 3)) (.int 1)) (.int 0))) (.bin .eq (.get u32 (v 2 (array 3)) (.int 2)) (.int 0))), by
    intro _ p ρ hs
    simp only [givenCons,givenNil,and_true] at hs
    obtain ⟨h0,h3,h4,h5,h6⟩ := hs
    simp at *
    simp_all
    exact ⟨⟨h5 (.int 0) .math (by decide) (by decide) (by decide),
      h4 (.int 1) .math (by decide) (by decide)⟩,
      h4 (.int 2) .math (by decide) (by decide)⟩⟩

def r9_0 : Recipe :=
  ⟨[(.bin .and (.bin .le (.int 0) (v 1 usize)) (.bin .le (v 1 usize) (.int 18446744073709551615))),
    (.bin .and (.bin .le (v 1 usize) (v 2 usize)) (.bin .le (v 2 usize) (.len (v 0 sliceTy)))),
    (.bin .eq (.len (v 4 sliceTy)) (.len (v 0 sliceTy))),
    (.bin .and (.bin .le (v 1 usize) (v 5 mint)) (.bin .lt (v 5 mint) (v 2 usize)))],
   (.bin .and (.bin .le (.int 0) (v 5 mint)) (.bin .lt (v 5 mint) (.len (v 4 sliceTy)))), by
    intro _ p ρ hs
    simp only [givenCons,givenNil,and_true] at hs
    obtain ⟨h1,h4,h6,h7⟩ := hs
    simp at *
    simp_all <;> omega⟩

def r9_1 : Recipe :=
  ⟨[(.bin .and (.bin .le (.int 0) (v 5 mint)) (.bin .lt (v 5 mint) (.len (v 4 sliceTy))))],
   (.bin .and (.bin .le (.int 0) (v 5 mint)) (.bin .lt (v 5 mint) (.len (v 4 sliceTy)))), by
    intro _ p ρ hs
    simp only [givenCons,givenNil,and_true] at hs
    rcases hs with h8
    simp at *
    simp_all <;> omega⟩

def r9_2 : Recipe :=
  ⟨[(.bin .eq (.len (v 4 sliceTy)) (.len (v 0 sliceTy))),
    (.bin .and (.bin .le (.int 0) (v 5 mint)) (.bin .lt (v 5 mint) (.len (v 4 sliceTy))))],
   (.bin .and (.bin .le (.int 0) (v 5 mint)) (.bin .lt (v 5 mint) (.len (v 0 sliceTy)))), by
    intro _ p ρ hs
    simp only [givenCons,givenNil,and_true] at hs
    obtain ⟨h6,h8⟩ := hs
    simp at *
    simp_all <;> omega⟩

def r9_3 : Recipe :=
  ⟨[(.bin .and (.bin .le (v 1 usize) (v 2 usize)) (.bin .le (v 2 usize) (.len (v 0 sliceTy)))),
    (.bin .eq (v 4 usize) (v 1 usize))],
   (.bin .and (.bin .and (.bin .le (v 1 usize) (v 4 usize)) (.bin .le (v 4 usize) (v 2 usize))) (.bin .le (v 2 usize) (.len (v 0 sliceTy)))), by
    intro _ p ρ hs
    simp only [givenCons,givenNil,and_true] at hs
    obtain ⟨h4,h5⟩ := hs
    simp at *
    simp_all <;> omega⟩

def r9_4 : Recipe :=
  ⟨[(.bin .and (.bin .le (.int 0) (v 1 usize)) (.bin .le (v 1 usize) (.int 18446744073709551615))),
    (.bin .and (.bin .and (.bin .le (v 1 usize) (v 4 usize)) (.bin .le (v 4 usize) (v 2 usize))) (.bin .le (v 2 usize) (.len (v 0 sliceTy)))),
    (.bin .and (.bin .le (v 1 usize) (v 5 mint)) (.bin .lt (v 5 mint) (v 4 usize)))],
   (.bin .and (.bin .le (.int 0) (v 5 mint)) (.bin .lt (v 5 mint) (.len (v 0 sliceTy)))), by
    intro _ p ρ hs
    simp only [givenCons,givenNil,and_true] at hs
    obtain ⟨h1,h7,h8⟩ := hs
    simp at *
    omega⟩

def r9_5 : Recipe :=
  ⟨[(.bin .eq (v 4 usize) (v 1 usize))],
   (.all 17 mint (.bin .imp (.bin .and (.bin .le (v 1 usize) (b 17)) (.bin .lt (b 17) (v 4 usize))) (.bin .eq (.get u32 (v 0 sliceTy) (b 17)) (v 3 u32)))), by
    intro _ p ρ hs
    simp only [givenCons,givenNil,and_true] at hs
    rcases hs with h5
    simp at *
    simp_all <;> omega⟩

def r9_6 : Recipe :=
  ⟨[(.bin .and (.bin .le (.int 0) (v 5 mint)) (.bin .lt (v 5 mint) (.len (v 0 sliceTy))))],
   (.bin .and (.bin .le (.int 0) (v 5 mint)) (.bin .lt (v 5 mint) (.len (v 0 sliceTy)))), by
    intro _ p ρ hs
    simp only [givenCons,givenNil,and_true] at hs
    rcases hs with h9
    simp at *
    simp_all <;> omega⟩

def r9_8 : Recipe :=
  ⟨[],
   (.all 19 mint (.bin .imp (.bin .and (.bin .le (.int 0) (b 19)) (.bin .lt (b 19) (.len (v 0 sliceTy)))) (.bin .imp (.bin .or (.bin .lt (b 19) (v 1 usize)) (.bin .le (v 4 usize) (b 19))) (.bin .eq (.get u32 (v 0 sliceTy) (b 19)) (.get u32 (v 0 sliceTy) (b 19)))))), by
    intro _ p ρ _
    simp⟩

def r9_9 : Recipe :=
  ⟨[(.bin .and (.bin .le (.int 0) (v 1 usize)) (.bin .le (v 1 usize) (.int 18446744073709551615))),
    (.bin .and (.bin .and (.bin .le (v 1 usize) (v 6 usize)) (.bin .le (v 6 usize) (v 2 usize))) (.bin .le (v 2 usize) (.len (v 5 sliceTy)))),
    (.bin .and (.bin .le (v 1 usize) (v 7 mint)) (.bin .lt (v 7 mint) (v 6 usize)))],
   (.bin .and (.bin .le (.int 0) (v 7 mint)) (.bin .lt (v 7 mint) (.len (v 5 sliceTy)))), by
    intro _ p ρ hs
    simp only [givenCons,givenNil,and_true] at hs
    obtain ⟨h1,h10,h11⟩ := hs
    simp at *
    omega⟩

def r9_10 : Recipe :=
  ⟨[(.bin .and (.bin .le (.int 0) (v 7 mint)) (.bin .lt (v 7 mint) (.len (v 5 sliceTy))))],
   (.bin .and (.bin .le (.int 0) (v 7 mint)) (.bin .lt (v 7 mint) (.len (v 5 sliceTy)))), by
    intro _ p ρ hs
    simp only [givenCons,givenNil,and_true] at hs
    rcases hs with h12
    simp at *
    simp_all <;> omega⟩

def r9_11 : Recipe :=
  ⟨[(.bin .eq (.len (v 5 sliceTy)) (.len (v 0 sliceTy))),
    (.bin .and (.bin .le (.int 0) (v 7 mint)) (.bin .lt (v 7 mint) (.len (v 5 sliceTy))))],
   (.bin .and (.bin .le (.int 0) (v 7 mint)) (.bin .lt (v 7 mint) (.len (v 0 sliceTy)))), by
    intro _ p ρ hs
    simp only [givenCons,givenNil,and_true] at hs
    obtain ⟨h9,h12⟩ := hs
    simp at *
    simp_all <;> omega⟩

def r9_12 : Recipe :=
  ⟨[(.bin .and (.bin .and (.bin .le (v 1 usize) (v 6 usize)) (.bin .le (v 6 usize) (v 2 usize))) (.bin .le (v 2 usize) (.len (v 5 sliceTy)))),
    (.bin .eq (v 7 bool) (.test false (.bin .lt (v 6 usize) (v 2 usize)))),
    (.bin .eq (v 7 bool) Term.yes),
    (.bin .eq (v 9 sliceTy) (.set false (v 5 sliceTy) (v 8 usize) (v 3 u32))),
    (.bin .eq (v 10 usize) (v 6 usize)),
    (.bin .eq (v 11 usize) (.bin .add (v 10 usize) (.int 1))),
    (.bin .eq (v 12 usize) (v 11 usize))],
   (.bin .and (.bin .and (.bin .le (v 1 usize) (v 12 usize)) (.bin .le (v 12 usize) (v 2 usize))) (.bin .le (v 2 usize) (.len (v 9 sliceTy)))), by
    intro _ p ρ hs
    simp only [givenCons,givenNil,and_true] at hs
    obtain ⟨h10,h13,h14,h18,h20,h22,h24⟩ := hs
    simp at *
    have test := onTrue h13 h14
    simp_all <;> omega⟩

def r9_13 : Recipe :=
  ⟨[(.bin .and (.bin .le (.int 0) (v 1 usize)) (.bin .le (v 1 usize) (.int 18446744073709551615))),
    (.bin .and (.bin .and (.bin .le (v 1 usize) (v 12 usize)) (.bin .le (v 12 usize) (v 2 usize))) (.bin .le (v 2 usize) (.len (v 9 sliceTy)))),
    (.bin .and (.bin .le (v 1 usize) (v 13 mint)) (.bin .lt (v 13 mint) (v 12 usize)))],
   (.bin .and (.bin .le (.int 0) (v 13 mint)) (.bin .lt (v 13 mint) (.len (v 9 sliceTy)))), by
    intro _ p ρ hs
    simp only [givenCons,givenNil,and_true] at hs
    obtain ⟨h1,h26,h27⟩ := hs
    simp at *
    omega⟩

def r9_14 : Recipe :=
  ⟨[(.bin .and (.bin .le (.int 0) (v 1 usize)) (.bin .le (v 1 usize) (.int 18446744073709551615))),
    (.all 17 mint (.bin .imp (.bin .and (.bin .le (v 1 usize) (b 17)) (.bin .lt (b 17) (v 6 usize))) (.bin .eq (.get u32 (v 5 sliceTy) (b 17)) (v 3 u32)))),
    (.bin .eq (v 8 usize) (v 6 usize)),
    (.bin .and (.bin .le (.int 0) (v 8 usize)) (.bin .le (v 8 usize) (.int 18446744073709551615))),
    (.bin .lt (v 8 usize) (.len (v 5 sliceTy))),
    (.bin .eq (v 9 sliceTy) (.set false (v 5 sliceTy) (v 8 usize) (v 3 u32))),
    (.bin .eq (v 10 usize) (v 6 usize)),
    (.bin .eq (v 11 usize) (.bin .add (v 10 usize) (.int 1))),
    (.bin .eq (v 12 usize) (v 11 usize))],
   (.all 17 mint (.bin .imp (.bin .and (.bin .le (v 1 usize) (b 17)) (.bin .lt (b 17) (v 12 usize))) (.bin .eq (.get u32 (v 9 sliceTy) (b 17)) (v 3 u32)))), by
    intro _ p ρ hs
    simp only [givenCons,givenNil,and_true] at hs
    obtain ⟨h1,h11,h15,h16,h17,h18,h20,h22,h24⟩ := hs
    simp at *
    simp_all
    intro d fit lo hi
    by_cases same : (ρ (.free 6 usize)).num = d.num
    · rw [← same]
      exact atIndex _ _ _ _ h16.1 h17
    · rw [away _ _ _ _ _ h16.1 (by omega) same]
      exact h11 d fit lo (by omega)⟩

def r9_15 : Recipe :=
  ⟨[(.bin .and (.bin .le (.int 0) (v 13 mint)) (.bin .lt (v 13 mint) (.len (v 9 sliceTy))))],
   (.bin .and (.bin .le (.int 0) (v 13 mint)) (.bin .lt (v 13 mint) (.len (v 9 sliceTy)))), by
    intro _ p ρ hs
    simp only [givenCons,givenNil,and_true] at hs
    rcases hs with h28
    simp at *
    simp_all <;> omega⟩

def r9_16 : Recipe :=
  ⟨[(.bin .eq (.len (v 5 sliceTy)) (.len (v 0 sliceTy))),
    (.bin .eq (v 9 sliceTy) (.set false (v 5 sliceTy) (v 8 usize) (v 3 u32))),
    (.bin .and (.bin .le (.int 0) (v 13 mint)) (.bin .lt (v 13 mint) (.len (v 9 sliceTy))))],
   (.bin .and (.bin .le (.int 0) (v 13 mint)) (.bin .lt (v 13 mint) (.len (v 0 sliceTy)))), by
    intro _ p ρ hs
    simp only [givenCons,givenNil,and_true] at hs
    obtain ⟨h9,h18,h28⟩ := hs
    simp at *
    simp_all <;> omega⟩

def r9_17 : Recipe :=
  ⟨[(.bin .and (.bin .and (.bin .le (v 1 usize) (v 6 usize)) (.bin .le (v 6 usize) (v 2 usize))) (.bin .le (v 2 usize) (.len (v 5 sliceTy)))),
    (.all 19 mint (.bin .imp (.bin .and (.bin .le (.int 0) (b 19)) (.bin .lt (b 19) (.len (v 5 sliceTy)))) (.bin .imp (.bin .or (.bin .lt (b 19) (v 1 usize)) (.bin .le (v 6 usize) (b 19))) (.bin .eq (.get u32 (v 5 sliceTy) (b 19)) (.get u32 (v 0 sliceTy) (b 19)))))),
    (.bin .eq (v 8 usize) (v 6 usize)),
    (.bin .and (.bin .le (.int 0) (v 8 usize)) (.bin .le (v 8 usize) (.int 18446744073709551615))),
    (.bin .eq (v 9 sliceTy) (.set false (v 5 sliceTy) (v 8 usize) (v 3 u32))),
    (.bin .eq (v 10 usize) (v 6 usize)),
    (.bin .eq (v 11 usize) (.bin .add (v 10 usize) (.int 1))),
    (.bin .eq (v 12 usize) (v 11 usize))],
   (.all 19 mint (.bin .imp (.bin .and (.bin .le (.int 0) (b 19)) (.bin .lt (b 19) (.len (v 9 sliceTy)))) (.bin .imp (.bin .or (.bin .lt (b 19) (v 1 usize)) (.bin .le (v 12 usize) (b 19))) (.bin .eq (.get u32 (v 9 sliceTy) (b 19)) (.get u32 (v 0 sliceTy) (b 19)))))), by
    intro _ p ρ hs
    simp only [givenCons,givenNil,and_true] at hs
    obtain ⟨h10,h12,h15,h16,h18,h20,h22,h24⟩ := hs
    simp at *
    simp_all
    intro d fit lo hi outside
    rw [away _ _ _ _ _ h16.1 lo (by omega)]
    exact h12 d fit lo hi (by omega)⟩

def r9_18 : Recipe :=
  ⟨[(.bin .and (.bin .and (.bin .le (v 1 usize) (v 6 usize)) (.bin .le (v 6 usize) (v 2 usize))) (.bin .le (v 2 usize) (.len (v 5 sliceTy)))),
    (.bin .eq (v 10 usize) (v 6 usize)),
    (.bin .eq (v 11 usize) (.bin .add (v 10 usize) (.int 1))),
    (.bin .eq (v 12 usize) (v 11 usize))],
   (.bin .and (.bin .le (.int 0) (.bin .sub (v 2 usize) (v 6 usize))) (.bin .lt (.bin .sub (v 2 usize) (v 12 usize)) (.bin .sub (v 2 usize) (v 6 usize)))), by
    intro _ p ρ hs
    simp only [givenCons,givenNil,and_true] at hs
    obtain ⟨h10,h20,h22,h24⟩ := hs
    simp at *
    simp_all <;> omega⟩

def r9_19 : Recipe :=
  ⟨[(.bin .and (.bin .and (.bin .le (v 1 usize) (v 6 usize)) (.bin .le (v 6 usize) (v 2 usize))) (.bin .le (v 2 usize) (.len (v 5 sliceTy)))),
    (.bin .eq (v 7 bool) (.test false (.bin .lt (v 6 usize) (v 2 usize)))),
    (.bin .eq (v 7 bool) Term.yes)],
   (.bin .lt (v 6 usize) (.len (v 5 sliceTy))), by
    intro _ p ρ hs
    simp only [givenCons,givenNil,and_true] at hs
    obtain ⟨h10,h13,h14⟩ := hs
    simp at *
    have test := onTrue h13 h14
    simp_all <;> omega⟩

def r9_20 : Recipe :=
  ⟨[(.bin .and (.bin .le (.int 0) (v 2 usize)) (.bin .le (v 2 usize) (.int 18446744073709551615))),
    (.bin .and (.bin .le (.int 0) (v 6 usize)) (.bin .le (v 6 usize) (.int 18446744073709551615))),
    (.bin .eq (v 7 bool) (.test false (.bin .lt (v 6 usize) (v 2 usize)))),
    (.bin .eq (v 7 bool) Term.yes),
    (.bin .eq (v 10 usize) (v 6 usize))],
   (.bin .and (.bin .le (.int 0) (.bin .add (v 10 usize) (.int 1))) (.bin .le (.bin .add (v 10 usize) (.int 1)) (.int 18446744073709551615))), by
    intro _ p ρ hs
    simp only [givenCons,givenNil,and_true] at hs
    obtain ⟨h2,h8,h13,h14,h20⟩ := hs
    simp at *
    have test := onTrue h13 h14
    simp_all <;> omega⟩

def r9_21 : Recipe :=
  ⟨[(.bin .and (.bin .and (.bin .le (v 1 usize) (v 6 usize)) (.bin .le (v 6 usize) (v 2 usize))) (.bin .le (v 2 usize) (.len (v 5 sliceTy)))),
    (.all 17 mint (.bin .imp (.bin .and (.bin .le (v 1 usize) (b 17)) (.bin .lt (b 17) (v 6 usize))) (.bin .eq (.get u32 (v 5 sliceTy) (b 17)) (v 3 u32)))),
    (.bin .eq (v 7 bool) (.test false (.bin .lt (v 6 usize) (v 2 usize)))),
    (.bin .eq (v 7 bool) Term.no)],
   (.all 7 mint (.bin .imp (.bin .and (.bin .le (v 1 usize) (b 7)) (.bin .lt (b 7) (v 2 usize))) (.bin .eq (.get u32 (v 5 sliceTy) (b 7)) (v 3 u32)))), by
    intro _ p ρ hs
    simp only [givenCons,givenNil,and_true] at hs
    obtain ⟨h10,h11,h13,h14⟩ := hs
    simp at *
    have test := onFalse h13 h14
    intro d fit lo hi
    exact h11 d fit lo (by omega)⟩

def r9_22 : Recipe :=
  ⟨[(.bin .and (.bin .and (.bin .le (v 1 usize) (v 6 usize)) (.bin .le (v 6 usize) (v 2 usize))) (.bin .le (v 2 usize) (.len (v 5 sliceTy)))),
    (.all 19 mint (.bin .imp (.bin .and (.bin .le (.int 0) (b 19)) (.bin .lt (b 19) (.len (v 5 sliceTy)))) (.bin .imp (.bin .or (.bin .lt (b 19) (v 1 usize)) (.bin .le (v 6 usize) (b 19))) (.bin .eq (.get u32 (v 5 sliceTy) (b 19)) (.get u32 (v 0 sliceTy) (b 19)))))),
    (.bin .eq (v 7 bool) (.test false (.bin .lt (v 6 usize) (v 2 usize)))),
    (.bin .eq (v 7 bool) Term.no)],
   (.all 9 mint (.bin .imp (.bin .and (.bin .le (.int 0) (b 9)) (.bin .lt (b 9) (.len (v 5 sliceTy)))) (.bin .imp (.bin .or (.bin .lt (b 9) (v 1 usize)) (.bin .le (v 2 usize) (b 9))) (.bin .eq (.get u32 (v 5 sliceTy) (b 9)) (.get u32 (v 0 sliceTy) (b 9)))))), by
    intro _ p ρ hs
    simp only [givenCons,givenNil,and_true] at hs
    obtain ⟨h10,h12,h13,h14⟩ := hs
    simp at *
    have test := onFalse h13 h14
    intro d fit lo hi outside
    exact h12 d fit lo hi (by omega)⟩

def rows : List (List Recipe) :=
  [[],[],[],[],[],
   [r5_0, r5_1, r5_2, r5_3, r5_4, r5_5],
   [r6_0, r6_1, r6_2],
   [r7_0, r7_1, r7_2, r7_3, r7_4],
   [r8_0, r7_1, r7_2, r7_3, r8_4],
   [r9_0, r9_1, r9_2, r9_3, r9_4, r9_5, r9_6, r9_6, r9_8, r9_9, r9_10, r9_11, r9_12, r9_13, r9_14, r9_15, r9_16, r9_17, r9_18, r9_19, r9_20, r9_21, r9_22]]

end Makoto.S1.Raw.Full.Goal.ArrayRecipe.Fill
