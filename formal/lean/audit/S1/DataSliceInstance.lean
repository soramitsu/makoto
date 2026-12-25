import DataLoanInstance

/-! Programs with slices that meet the premises, and programs that need them.
    An array of three optional boxes is lent as a slice, whole or as a range.
    The runs are evaluated by the kernel. -/
namespace Makoto.S1.Raw.Full.Calls.SliceExample
open Schema Static Full.Example Static.Example Calls.Example LoanExample
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

abbrev Part : Ty := .Slice Holder
abbrev Size : Ty := .Int .Usize
def cells (n : Nat) : Ty := .Array Holder n
def row (xs : List Value) : Value := .node .array xs
def three : Value := row [holds 7 true,holds 8 false,holds 9 true]
abbrev limits : Budget := ⟨60,3⟩
abbrev known : List Fault := [.bounds,.overflow,.divZero,.shift,.variant,.unreachable,.limit]

/-! A function that empties one element of a slice. -/

def wipeCode : Block := [at' 1 (.BoundsCheck 2 (.Copy 1) ⟨0,[]⟩),at' 2 (.Drop ⟨0,[.Index 2]⟩),at' 3 (.Let 3 .None),
  at' 4 (.Assign ⟨0,[.Index 2]⟩ (.Move 3)),at' 5 (.Return none)]
def wipeFn : Func := body [⟨0,.RefMut⟩,⟨1,.Value⟩] .Unit [local' "s" Part,local' "i" Size,temp 0 Size,local' "t" Holder] wipeCode

/-- A caller that lends its whole array. -/
def wholeCode : Block := [at' 1 (.Let 2 (.Use (.Move 0))),at' 2 (.Call none (.Fn 1) [.Mut ⟨2,[]⟩,.Value (.Copy 1)] []),
  at' 3 (.Return (some (.Move 2)))]
def wholeFn : Func := body [⟨0,.Value⟩,⟨1,.Value⟩] (cells 3) [local' "p" (cells 3),local' "i" Size,mutable "x" (cells 3)] wholeCode
def whole' : Program := several [wholeFn,wipeFn]

theorem wholeAccepted : Calls.accepts sure whole' = true := by decide +kernel

/-- Every array of three options with distinct boxes and every index will do. -/
theorem wholeRuns {v i : Value} (good : Admissible whole' wholeFn [v,i]) (b : Budget) (n : Nat) :
    (∃ out, enter whole' 0 [v,i] b n = .success out) ∨
    ∃ why j ticks, enter whole' 0 [v,i] b n = .rejected why j ticks ∧ why ∈ known :=
  outcome sureLend wholeAccepted rfl rfl good fun _ _ _ => noDuty

theorem wholeAdmits : Admissible whole' wholeFn [three,index 1] :=
  (readyOk (fid := 0) (n := 40) (b := limits) (by decide +kernel) rfl).1

/-- The write through the slice reaches the array of the caller. -/
theorem wholeReturns : answer? (enter whole' 0 [three,index 1] limits 40) = some (row [holds 7 true,gone,holds 9 true]) := by
  decide +kernel

/-! A range of the array. The bounds are those of the check. -/

def rangeCode (lo hi : Nat) : Block := [at' 1 (.Let 4 (.Use (.Move 0))),at' 2 (.RangeCheck ⟨4,[]⟩ (.Copy 1) (.Copy 2) 5 6),
  at' 3 (.Call none (.Fn 1) [.Mut ⟨4,[.Range lo hi]⟩,.Value (.Copy 3)] []),at' 4 (.Return (some (.Move 4)))]
def rangeFn (lo hi : Nat) : Func := body [⟨0,.Value⟩,⟨1,.Value⟩,⟨2,.Value⟩,⟨3,.Value⟩] (cells 3)
  [local' "p" (cells 3),local' "a" Size,local' "b" Size,local' "i" Size,mutable "x" (cells 3),temp 0 Size,temp 1 Size] (rangeCode lo hi)
def range (lo hi : Nat) : Program := several [rangeFn lo hi,wipeFn]

theorem rangeAccepted : Calls.accepts sure (range 5 6) = true := by decide +kernel

theorem rangeReturns :
    answer? (enter (range 5 6) 0 [three,index 1,index 3,index 0] limits 40) = some (row [holds 7 true,gone,holds 9 true]) := by
  decide +kernel

/-- The checks stop a range that is reversed or too long, and an index into an
    empty range. -/
theorem rangeStops :
    reason (enter (range 5 6) 0 [three,index 2,index 1,index 0] limits 40) = some .bounds ∧
    reason (enter (range 5 6) 0 [three,index 1,index 4,index 0] limits 40) = some .bounds ∧
    reason (enter (range 5 6) 0 [three,index 3,index 3,index 0] limits 40) = some .bounds := by decide +kernel

/-- Bounds that no check of a range has set, or that it has set in the other
    order, are refused. The run lends a part that does not exist. -/
theorem uncheckedRefused : Calls.accepts places (range 1 2) = false ∧ Calls.accepts places (range 6 5) = false := by decide +kernel

def bare (lo hi : Nat) : Program := several [body (rangeFn lo hi).params (cells 3) (rangeFn lo hi).locals
  ((rangeCode lo hi).eraseIdx 1),wipeFn]

theorem uncheckedInvalid :
    reason (enter (bare 1 2) 0 [three,index 2,index 1,index 0] limits 40) = some .invalid ∧
    reason (enter (bare 1 2) 0 [three,index 1,index 4,index 0] limits 40) = some .invalid ∧
    reason (enter (range 6 5) 0 [three,index 1,index 2,index 0] limits 40) = some .invalid := by decide +kernel

/-! The index of an element is bounds-checked against its own slice. -/

def otherCode (base : Nat) : Block := [at' 1 (.BoundsCheck 3 (.Copy 2) ⟨base,[]⟩),
  at' 2 (.Call none (.Fn 2) [.Shared ⟨1,[.Index 3]⟩] []),at' 3 (.Return none)]
def otherFn (base : Nat) : Func := body [⟨0,.Ref⟩,⟨1,.Ref⟩,⟨2,.Value⟩] .Unit
  [local' "s" Part,local' "t" Part,local' "i" Size,temp 0 Size] (otherCode base)
def lookFn : Func := body [⟨0,.Ref⟩] .Unit [local' "x" Holder] [at' 1 (.Return none)]
def splitCode : Block := [at' 1 (.RangeCheck ⟨0,[]⟩ (.Copy 1) (.Copy 2) 5 6),at' 2 (.RangeCheck ⟨0,[]⟩ (.Copy 2) (.Copy 3) 7 8),
  at' 3 (.Call none (.Fn 1) [.Shared ⟨0,[.Range 5 6]⟩,.Shared ⟨0,[.Range 7 8]⟩,.Value (.Copy 4)] []),at' 4 (.Drop ⟨0,[]⟩),at' 5 (.Return none)]
def splitFn : Func := body [⟨0,.Value⟩,⟨1,.Value⟩,⟨2,.Value⟩,⟨3,.Value⟩,⟨4,.Value⟩] .Unit
  [local' "p" (cells 3),local' "a" Size,local' "b" Size,local' "c" Size,local' "i" Size,temp 0 Size,temp 1 Size,temp 2 Size,temp 3 Size] splitCode
def split (base : Nat) : Program := several [splitFn,otherFn base,lookFn]

theorem otherVerdicts : Calls.accepts sure (split 1) = true ∧ Calls.accepts places (split 0) = false := by decide +kernel

/-- The first slice has two elements and the second has one. -/
theorem otherInvalid :
    reason (enter (split 1) 0 [three,index 0,index 2,index 3,index 1] limits 40) = some .bounds ∧
    answer? (enter (split 1) 0 [three,index 0,index 2,index 3,index 0] limits 40) = some unit ∧
    reason (enter (split 0) 0 [three,index 0,index 2,index 3,index 1] limits 40) = some .invalid := by decide +kernel

/-! What a loan of the slice leaves. The length stays, so a checked index
    stays. The variant of an element does not stay. -/

def afterCode (last : List Stmt) : Block := [at' 1 (.BoundsCheck 2 (.Copy 1) ⟨0,[]⟩),at' 2 (.VariantCheck ⟨0,[.Index 2]⟩ 1),
  at' 3 (.Call none (.Fn 2) [.Mut ⟨0,[]⟩,.Value (.Copy 1)] [])] ++ last ++ [at' 6 (.Return none)]
def afterFn (last : List Stmt) : Func := body [⟨0,.RefMut⟩,⟨1,.Value⟩] .Unit
  [local' "s" Part,local' "i" Size,temp 0 Size,local' "t" .Bool] (afterCode last)
def after (last : List Stmt) : Program := several [wholeFn,afterFn last,wipeFn]

/-- The checked index still names an element. -/
def again : List Stmt := [at' 5 (.VariantCheck ⟨0,[.Index 2]⟩ 0)]
/-- The payload is read under the old check of the variant. -/
def payload : List Stmt := [at' 4 (.Let 3 (.Load ⟨0,[.Index 2,.Variant 1,.Field 0,.Deref]⟩))]

theorem afterVerdicts : Calls.accepts sure (after again) = true ∧ Calls.accepts places (after payload) = false := by decide +kernel

theorem afterRuns : answer? (enter (after again) 0 [three,index 0] limits 40) = some (row [gone,holds 8 false,holds 9 true]) := by
  decide +kernel

theorem staleInvalid : reason (enter (after payload) 0 [three,index 0] limits 40) = some .invalid := by decide +kernel

/-! An element that a function drops has to come back before it returns. -/

def dropsFn : Func := body [⟨0,.RefMut⟩,⟨1,.Value⟩] .Unit [local' "s" Part,local' "i" Size,temp 0 Size]
  [at' 1 (.BoundsCheck 2 (.Copy 1) ⟨0,[]⟩),at' 2 (.Drop ⟨0,[.Index 2]⟩),at' 3 (.Return none)]
def drops : Program := several [wholeFn,dropsFn]

theorem dropsRefused : Calls.accepts places drops = false := by decide +kernel
theorem dropsInvalid : reason (enter drops 0 [three,index 0] limits 40) = some .invalid := by decide +kernel

/-! Two loans of one array: two ranges, or an index and a range. The rule
    accepts both programs and leaves an obligation. -/

def twoCode (one two : Arg) (check : Stmt) : Block := [at' 1 (.Let 5 (.Use (.Move 0))),
  at' 2 (.RangeCheck ⟨5,[]⟩ (.Copy 1) (.Copy 2) 6 7),check,at' 4 (.Call none (.Fn 1) [one,two] []),at' 5 (.Return (some (.Move 5)))]
def twoFn (one two : Arg) (check : Stmt) : Func := body [⟨0,.Value⟩,⟨1,.Value⟩,⟨2,.Value⟩,⟨3,.Value⟩,⟨4,.Value⟩] (cells 3)
  [local' "p" (cells 3),local' "a" Size,local' "b" Size,local' "c" Size,local' "d" Size,mutable "x" (cells 3),
   temp 0 Size,temp 1 Size,temp 2 Size,temp 3 Size] (twoCode one two check)
def idleFn (one : ParamMode) (t u : Ty) : Func := body [⟨0,one⟩,⟨1,.RefMut⟩] .Unit [local' "s" t,local' "t" u] [at' 1 (.Return none)]

def ranges : Program := several [twoFn (.Mut ⟨5,[.Range 6 7]⟩) (.Mut ⟨5,[.Range 8 9]⟩)
  (at' 3 (.RangeCheck ⟨5,[]⟩ (.Copy 3) (.Copy 4) 8 9)),idleFn .RefMut Part Part]
def beside : Program := several [twoFn (.Shared ⟨5,[.Range 6 7]⟩) (.Mut ⟨5,[.Index 8]⟩)
  (at' 3 (.BoundsCheck 8 (.Copy 3) ⟨5,[]⟩)),idleFn .Ref Part Holder]

theorem rangesVerdicts : Calls.accepts places ranges = true ∧ Calls.accepts sure ranges = false ∧
    Calls.accepts places beside = true ∧ Calls.accepts sure beside = false := by decide +kernel

/-- The claims that the two calls leave. -/
theorem rangesDuties :
    duties [.Mut ⟨5,[.Range 6 7]⟩,.Mut ⟨5,[.Range 8 9]⟩] = [.between 6 7 8 9] ∧
    duties [.Shared ⟨5,[.Range 6 7]⟩,.Mut ⟨5,[.Index 8]⟩] = [.outside 8 6 7] := by decide +kernel

def cuts (a b c d : Int) : List Value := [three,index a,index b,index c,index d]

/-- Ranges that touch, in both orders, and an empty range inside the other one
    meet the obligation. So does an index before or after the range. -/
theorem rangesMeet :
    (ready' ranges 0 (cuts 0 1 1 3) limits 40 && ready' ranges 0 (cuts 1 3 0 1) limits 40 &&
     ready' ranges 0 (cuts 1 1 0 3) limits 40 && ready' ranges 0 (cuts 0 3 2 2) limits 40 &&
     ready' beside 0 (cuts 1 3 0 0) limits 40 && ready' beside 0 (cuts 0 2 2 0) limits 40) = true := by decide +kernel

theorem rangesRun (n : Nat) :
    (∃ out, enter ranges 0 (cuts 0 1 1 3) limits n = .success out) ∨
    ∃ why i ticks, enter ranges 0 (cuts 0 1 1 3) limits n = .rejected why i ticks ∧ why ∈ known :=
  metRuns (n := 40) rangesVerdicts.1 rfl rfl (by decide +kernel) n

theorem besideRuns (n : Nat) :
    (∃ out, enter beside 0 (cuts 1 3 0 0) limits n = .success out) ∨
    ∃ why i ticks, enter beside 0 (cuts 1 3 0 0) limits n = .rejected why i ticks ∧ why ∈ known :=
  metRuns (n := 40) rangesVerdicts.2.2.1 rfl rfl (by decide +kernel) n

/-- The store of the caller when it makes the call. -/
def twoStore (a b c d : Int) : Store := ⟨[empty,index a,index b,index c,index d,three,index a,index b,index c,index d],[],[]⟩

/-- Ranges that share an element, and an index in the range, break the
    obligation, and the calls are ill-formed. -/
theorem rangesInvalid :
    reason (enter ranges 0 (cuts 0 2 1 3) limits 40) = some .invalid ∧
    reason (enter ranges 0 (cuts 1 2 0 3) limits 40) = some .invalid ∧
    reason (enter beside 0 (cuts 0 2 1 0) limits 40) = some .invalid ∧
    ¬ Disjoint (twoStore 0 2 1 3) [.Mut ⟨5,[.Range 6 7]⟩,.Mut ⟨5,[.Range 8 9]⟩] ∧
    ¬ Disjoint (twoStore 1 2 0 3) [.Mut ⟨5,[.Range 6 7]⟩,.Mut ⟨5,[.Range 8 9]⟩] ∧
    ¬ Disjoint (twoStore 0 2 1 0) [.Shared ⟨5,[.Range 6 7]⟩,.Mut ⟨5,[.Index 8]⟩] := by
  simp only [← owedIff]; decide +kernel

/-- One range twice, and a range beside the whole array, are refused. -/
def same' (two : Arg) : Program := several [twoFn (.Mut ⟨5,[.Range 6 7]⟩) two (at' 3 (.Let 8 (.Use (.Copy 3)))),idleFn .RefMut Part Part]
theorem sameRefused : Calls.accepts places (same' (.Mut ⟨5,[.Range 6 7]⟩)) = false ∧
    Calls.accepts places (same' (.Mut ⟨5,[]⟩)) = false := by decide +kernel
theorem sameInvalid : reason (enter (same' (.Mut ⟨5,[.Range 6 7]⟩)) 0 (cuts 0 1 0 0) limits 40) = some .invalid ∧
    reason (enter (same' (.Mut ⟨5,[]⟩)) 0 (cuts 0 1 0 0) limits 40) = some .invalid := by decide +kernel

#print axioms wholeRuns
#print axioms wholeReturns
#print axioms uncheckedInvalid
#print axioms otherInvalid
#print axioms staleInvalid
#print axioms dropsInvalid
#print axioms rangesRun
#print axioms rangesInvalid
#print axioms sameInvalid
end Makoto.S1.Raw.Full.Calls.SliceExample
