import DataCallMeet
import DataCallInstance

/-! Programs with loans of whole locals that meet the premises, and programs
    that need them. -/
namespace Makoto.S1.Raw.Full.Calls.LoanExample
open Schema Static Full.Example Static.Example Calls.Example
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536

abbrev Holder : Ty := .Option owner
def holds (a : Nat) (x : Bool) : Value := .node .some [boxed a (bit x)]
def gone : Value := .node .none []

/-! A function that empties a local of its caller through an exclusive loan. -/

def clearCode : Block := [at' 1 (.Drop ⟨0,[]⟩),at' 2 (.Let 1 .None),at' 3 (.Assign ⟨0,[]⟩ (.Move 1)),at' 4 (.Return none)]
def clearFn : Func := body [⟨0,.RefMut⟩] .Unit [local' "x" Holder,local' "t" Holder] clearCode

def emptyCode : Block := [at' 1 (.Let 1 (.Use (.Move 0))),at' 2 (.Call none (.Fn 1) [.Mut ⟨1,[]⟩] []),at' 3 (.Return (some (.Move 1)))]
def emptyFn : Func := body [⟨0,.Value⟩] Holder [local' "p" Holder,mutable "x" Holder] emptyCode
def emptied : Program := several [emptyFn,clearFn]

theorem emptiedAccepted : Calls.accepts sure emptied = true := by decide

theorem emptiedAdmits (a : Nat) (x : Bool) : Admissible emptied emptyFn [holds a x] := by
  refine ⟨rfl,?_,?_,?_⟩
  · intro i v d here decl
    match i with
    | 0 =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at here; subst here; cases decl; cases x <;> rfl
    | i+1 => simp at here
  · simp [holds,Value.every,filled,boxed,bit]
  · simp [holds,Value.owners,Kind.owns,boxed,bit]

/-- The premises hold for a program that lends a local with a box. -/
theorem emptiedRuns (a : Nat) (x : Bool) (budget : Budget) (n : Nat) :
    (∃ out, enter emptied 0 [holds a x] budget n = .success out) ∨
    ∃ why i ticks, enter emptied 0 [holds a x] budget n = .rejected why i ticks ∧
      why ∈ [Fault.bounds,.overflow,.divZero,.shift,.variant,.unreachable,.limit] :=
  outcome sureLend emptiedAccepted rfl rfl (emptiedAdmits a x) fun _ _ _ => noDuty

/-- A check of the variant, then a loan, then a read under the check. -/
def staleCode : Block := [at' 1 (.Let 1 (.Use (.Move 0))),at' 2 (.VariantCheck ⟨1,[]⟩ 1),
  at' 3 (.Call none (.Fn 1) [.Mut ⟨1,[]⟩] []),at' 4 (.Let 2 (.Load ⟨1,[.Variant 1,.Field 0,.Deref]⟩)),
  at' 5 (.Drop ⟨1,[]⟩),at' 6 (.Return (some (.Copy 2)))]
def staleFn : Func := body [⟨0,.Value⟩] .Bool [local' "p" Holder,mutable "x" Holder,local' "y" .Bool] staleCode
def stale : Program := several [staleFn,clearFn]

/-- Two exclusive loans of one local. -/
def bothFn : Func := body [⟨0,.RefMut⟩,⟨1,.RefMut⟩] .Unit [local' "x" Holder,local' "y" Holder] [at' 1 (.Return none)]
def twiceCode : Block := [at' 1 (.Let 1 (.Use (.Move 0))),at' 2 (.Call none (.Fn 1) [.Mut ⟨1,[]⟩,.Mut ⟨1,[]⟩] []),
  at' 3 (.Return (some (.Move 1)))]
def twiceFn : Func := body [⟨0,.Value⟩] Holder [local' "p" Holder,mutable "x" Holder] twiceCode
def twice : Program := several [twiceFn,bothFn]

/-- The caller while the loan is open. -/
def lender (more : List Value) (a : List Nat) : Act := ⟨0,⟨[empty,empty]++more,a,[]⟩,[],[],none⟩

macro "facts" : tactic => `(tactic| simp [emptied,stale,twice,several,emptyFn,staleFn,twiceFn,bothFn,clearFn,body,lender,holds,gone])

/-- The caller sees what the callee wrote. -/
theorem emptiedReturns (a : Nat) (x : Bool) : answer? (enter emptied 0 [holds a x] ⟨40,2⟩ 40) = some gone := by
  have first : prepare emptied emptyFn [holds a x] = some ⟨[holds a x,empty],[],[]⟩ := by
    simp only [emptyFn,body,holds]; cases x <;> compute
  refine answerStart (f := emptyFn) ⟨by decide,rfl,rfl,rfl,first⟩ 40 ?_
  rw [turn ⟨⟨0,⟨[empty,holds a x],[],[]⟩,[],[],none⟩,[],1⟩ {} _ (by decide) (by
      show Calls.perform emptied _ (.Let ..) = _; facts; compute) (by facts; cases x <;> compute) rfl,
    Calls.Example.before',turn ⟨⟨1,⟨[holds a x,empty],[],[]⟩,[],[(0,some ⟨1,[]⟩)],none⟩,[lender [] []],0⟩ {} _ (by decide) (by
      show Calls.perform emptied _ (.Call ..) = _; facts; compute) (by facts; cases x <;> compute) rfl,
    Calls.Example.before',turn ⟨⟨1,⟨[empty,empty],[a],[]⟩,[],[(0,some ⟨1,[]⟩)],none⟩,[lender [] []],0⟩ {} _ (by decide) (by
      show Calls.perform emptied _ (.Drop ..) = _; facts; compute) (by facts; compute) rfl,
    Calls.Example.before',turn ⟨⟨1,⟨[empty,gone],[a],[]⟩,[],[(0,some ⟨1,[]⟩)],none⟩,[lender [] []],0⟩ {} _ (by decide) (by
      show Calls.perform emptied _ (.Let ..) = _; facts; compute) (by facts; compute) rfl,
    Calls.Example.before',turn ⟨⟨1,⟨[gone,empty],[a],[]⟩,[],[(0,some ⟨1,[]⟩)],none⟩,[lender [] []],0⟩ {} _ (by decide) (by
      show Calls.perform emptied _ (.Assign ..) = _; facts; compute) (by facts; compute) rfl,
    Calls.Example.before',turn ⟨⟨0,⟨[empty,gone],[a],[]⟩,[],[],none⟩,[],1⟩ {} _ (by decide) (by
      show Calls.perform emptied _ (.Return ..) = _; facts; compute) (by facts; compute) rfl,Calls.Example.before']
  exact last ⟨⟨0,⟨[empty,empty],[a],[]⟩,[],[],none⟩,[],1⟩ {} (by decide) (by
      show Calls.perform emptied _ (.Return ..) = _; facts; compute) (by facts; compute) rfl (by facts; compute)

/-! A check of the variant does not survive the loan. -/

theorem staleRefused : Calls.accepts sure stale = false := by decide

/-- The callee wrote `None`, so the checked payload does not exist. -/
theorem staleInvalid (a : Nat) (x : Bool) : reason (enter stale 0 [holds a x] ⟨40,2⟩ 40) = some .invalid := by
  have first : prepare stale staleFn [holds a x] = some ⟨[holds a x,empty,empty],[],[]⟩ := by
    simp only [staleFn,body,holds]; cases x <;> compute
  refine reasonStart (f := staleFn) ⟨by decide,rfl,rfl,rfl,first⟩ 40 ?_
  rw [turn ⟨⟨0,⟨[empty,holds a x,empty],[],[]⟩,[],[],none⟩,[],1⟩ {} _ (by decide) (by
      show Calls.perform stale _ (.Let ..) = _; facts; compute) (by facts; cases x <;> compute) rfl,
    Calls.Example.before,turn ⟨⟨0,⟨[empty,holds a x,empty],[],[]⟩,[],[],none⟩,[],1⟩ {} _ (by decide) (by
      show Calls.perform stale _ (.VariantCheck ..) = _; facts; compute; rfl) (by facts; cases x <;> compute) rfl,
    Calls.Example.before,turn ⟨⟨1,⟨[holds a x,empty],[],[]⟩,[],[(0,some ⟨1,[]⟩)],none⟩,[lender [empty] []],0⟩ {} _ (by decide) (by
      show Calls.perform stale _ (.Call ..) = _; facts; compute) (by facts; cases x <;> compute) rfl,
    Calls.Example.before,turn ⟨⟨1,⟨[empty,empty],[a],[]⟩,[],[(0,some ⟨1,[]⟩)],none⟩,[lender [empty] []],0⟩ {} _ (by decide) (by
      show Calls.perform stale _ (.Drop ..) = _; facts; compute) (by facts; compute) rfl,
    Calls.Example.before,turn ⟨⟨1,⟨[empty,gone],[a],[]⟩,[],[(0,some ⟨1,[]⟩)],none⟩,[lender [empty] []],0⟩ {} _ (by decide) (by
      show Calls.perform stale _ (.Let ..) = _; facts; compute) (by facts; compute) rfl,
    Calls.Example.before,turn ⟨⟨1,⟨[gone,empty],[a],[]⟩,[],[(0,some ⟨1,[]⟩)],none⟩,[lender [empty] []],0⟩ {} _ (by decide) (by
      show Calls.perform stale _ (.Assign ..) = _; facts; compute) (by facts; compute) rfl,
    Calls.Example.before,turn ⟨⟨0,⟨[empty,gone,empty],[a],[]⟩,[],[],none⟩,[],1⟩ {} _ (by decide) (by
      show Calls.perform stale _ (.Return ..) = _; facts; compute) (by facts; compute) rfl,
    Calls.Example.before]
  exact halts (by decide) (by show Calls.perform stale _ (.Let ..) = _; facts; compute)

/-! Two exclusive loans of one local. -/

theorem twiceRefused : Calls.accepts sure twice = false := by decide

theorem twiceInvalid (a : Nat) (x : Bool) : reason (enter twice 0 [holds a x] ⟨40,2⟩ 40) = some .invalid := by
  have first : prepare twice twiceFn [holds a x] = some ⟨[holds a x,empty],[],[]⟩ := by
    simp only [twiceFn,body,holds]; cases x <;> compute
  refine reasonStart (f := twiceFn) ⟨by decide,rfl,rfl,rfl,first⟩ 40 ?_
  rw [turn ⟨⟨0,⟨[empty,holds a x],[],[]⟩,[],[],none⟩,[],1⟩ {} _ (by decide) (by
      show Calls.perform twice _ (.Let ..) = _; facts; compute) (by facts; cases x <;> compute) rfl,
    Calls.Example.before]
  exact halts (by decide) (by show Calls.perform twice _ (.Call ..) = _; facts; compute)

/-! Two exclusive loans of elements. The rule accepts the program. It is safe
    exactly when the two indices differ, which is the obligation of the call. -/

def flags (a b : Bool) : Value := .node .array [bit a,bit b]
def swapFn : Func := body [⟨0,.RefMut⟩,⟨1,.RefMut⟩] .Unit [local' "x" .Bool,local' "y" .Bool] [at' 1 (.Return none)]
def pairCode : Block := [at' 1 (.Let 3 (.Use (.Copy 0))),at' 2 (.BoundsCheck 4 (.Copy 1) ⟨3,[]⟩),
  at' 3 (.BoundsCheck 5 (.Copy 2) ⟨3,[]⟩),
  at' 4 (.Call none (.Fn 1) [.Mut ⟨3,[.Index 4]⟩,.Mut ⟨3,[.Index 5]⟩] []),at' 5 (.Return none)]
def pairFn : Func := body [⟨0,.Value⟩,⟨1,.Value⟩,⟨2,.Value⟩] .Unit
  [local' "a" (.Array .Bool 2),local' "m" (.Int .Usize),local' "n" (.Int .Usize),mutable "x" (.Array .Bool 2),
   temp 0 (.Int .Usize),temp 1 (.Int .Usize)] pairCode
def pair : Program := several [pairFn,swapFn]

theorem pairAccepted : Calls.accepts places pair = true := by decide

/-- The obligation remains, so the stricter rule refuses. -/
theorem pairUnsure : Calls.accepts sure pair = false := by decide

def index (m : Int) : Value := number m .Usize

/-- The caller when it makes the call, with both indices checked. -/
def checkedPair (a b : Bool) (m n : Int) : Store :=
  ⟨[flags a b,index m,index n,flags a b,index m,index n],[],[⟨3,[],5,2,n.toNat⟩,⟨3,[],4,2,m.toNat⟩]⟩

/-- Equal indices break the obligation, and the call is ill-formed. -/
theorem pairInvalid (a b : Bool) :
    reason (enter pair 0 [flags a b,index 1,index 1] ⟨40,2⟩ 40) = some .invalid ∧
    ¬ Disjoint (checkedPair a b 1 1) [.Mut ⟨3,[.Index 4]⟩,.Mut ⟨3,[.Index 5]⟩] := by
  rw [← owedIff]; cases a <;> cases b <;> decide +kernel

/-- With the indices 0 and 1, every reached call meets its obligation. -/
theorem pairMeets (a b : Bool) : ready' pair 0 [flags a b,index 0,index 1] ⟨40,2⟩ 40 = true := by
  cases a <;> cases b <;> decide +kernel

/-- The obligation can be met, and then the program is safe. -/
theorem pairRuns (a b : Bool) (n : Nat) :
    (∃ out, enter pair 0 [flags a b,index 0,index 1] ⟨40,2⟩ n = .success out) ∨
    ∃ why i ticks, enter pair 0 [flags a b,index 0,index 1] ⟨40,2⟩ n = .rejected why i ticks ∧
      why ∈ [Fault.bounds,.overflow,.divZero,.shift,.variant,.unreachable,.limit] :=
  metRuns pairAccepted rfl rfl (pairMeets a b) n

#print axioms emptiedRuns
#print axioms emptiedReturns
#print axioms staleInvalid
#print axioms twiceInvalid
#print axioms pairInvalid
#print axioms pairRuns
end Makoto.S1.Raw.Full.Calls.LoanExample
