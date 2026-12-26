import DataVecInstance

/-! Entry functions that borrow from outside. The caller lends an option, an
    array as a slice and a vector. The runs are evaluated by the kernel. -/
namespace Makoto.S1.Raw.Full.Calls.EntryExample
open Schema Static Full.Example Static.Example Calls.Example LoanExample SliceExample VecExample
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

/-- What the parameter `k` holds at the end. -/
def left? (k : Nat) : Result → Option Value
  | .success out => out.memory.live.store.locals[k]?
  | .rejected .. => none

/-! Two exclusive options change places, and a shared one is only read. -/

def turnFn (last : List Stmt) : Func := body [⟨0,.RefMut⟩,⟨1,.RefMut⟩,⟨2,.Ref⟩] .Unit
  [local' "a" Holder,local' "b" Holder,local' "c" Holder] (at' 1 (.Call none (.Fn 1) [.Mut ⟨0,[]⟩,.Mut ⟨1,[]⟩] []) :: last ++ [at' 9 (.Return none)])
def turned (last : List Stmt) : Program := several [turnFn last,opFn Holder .MemSwap]
/-- An exclusive parameter that is empty at the end, and a shared one that is
    dropped. -/
def emptiedA : List Stmt := [at' 2 (.Drop ⟨0,[]⟩)]
def droppedC : List Stmt := [at' 2 (.Drop ⟨2,[]⟩)]

theorem turnedVerdicts : Calls.accepts sure (turned []) = true ∧ Calls.accepts places (turned emptiedA) = false ∧
    Calls.accepts places (turned droppedC) = false := by decide +kernel

theorem turnedRuns {x y z : Value} (good : Admissible (turned []) (turnFn []) [x,y,z]) (b : Budget) (n : Nat) :
    (∃ out, enter (turned []) 0 [x,y,z] b n = .success out) ∨
    ∃ why j ticks, enter (turned []) 0 [x,y,z] b n = .rejected why j ticks ∧ why ∈ known :=
  outcome sureLend turnedVerdicts.1 rfl rfl good fun _ _ _ => noDuty

theorem turnedReturns :
    left? 0 (enter (turned []) 0 [holds 7 true,gone,holds 8 false] limits 40) = some gone ∧
    left? 1 (enter (turned []) 0 [holds 7 true,gone,holds 8 false] limits 40) = some (holds 7 true) ∧
    left? 2 (enter (turned []) 0 [holds 7 true,gone,holds 8 false] limits 40) = some (holds 8 false) ∧
    retired? (enter (turned []) 0 [holds 7 true,gone,holds 8 false] limits 40) = some [] := by decide +kernel

theorem turnedInvalid :
    reason (enter (turned emptiedA) 0 [holds 7 true,gone,holds 8 false] limits 40) = some .invalid ∧
    reason (enter (turned droppedC) 0 [holds 7 true,gone,holds 8 false] limits 40) = some .invalid := by decide +kernel

/-! A slice from outside keeps its length. A vector from outside may lose
    elements, which are retired. -/

def shrinkCode (mid : List Stmt) : Block := [at' 1 (.Call none (.Fn 1) [.Mut ⟨0,[]⟩,.Value (.Copy 2)] []),
  at' 2 (.BoundsCheck 3 (.Copy 2) ⟨1,[]⟩)] ++ mid ++ [at' 9 (.Return none)]
def shrinkFn (mid : List Stmt) : Func := body [⟨0,.RefMut⟩,⟨1,.RefMut⟩,⟨2,.Value⟩] .Unit
  [local' "v" Stock,local' "s" (.Slice Holder),local' "n" Size,temp 0 Size,temp 1 Holder] (shrinkCode mid)
def shrink (mid : List Stmt) : Program := several [shrinkFn mid,opFn Holder .VecTruncate]
def renew : List Stmt := [at' 3 (.Drop ⟨1,[.Index 3]⟩),at' 4 (.Let 4 .None),at' 5 (.Assign ⟨1,[.Index 3]⟩ (.Move 4))]
def forgetful : List Stmt := [at' 3 (.Drop ⟨1,[.Index 3]⟩)]

theorem shrinkVerdicts : Calls.accepts sure (shrink renew) = true ∧ Calls.accepts places (shrink forgetful) = false := by
  decide +kernel

theorem shrinkRuns {v s n : Value} (good : Admissible (shrink renew) (shrinkFn renew) [v,s,n]) (b : Budget) (m : Nat) :
    (∃ out, enter (shrink renew) 0 [v,s,n] b m = .success out) ∨
    ∃ why j ticks, enter (shrink renew) 0 [v,s,n] b m = .rejected why j ticks ∧ why ∈ known :=
  outcome sureLend shrinkVerdicts.1 rfl rfl good fun _ _ _ => noDuty

def pairOf (a b : Nat) : Value := .node .array [holds a true,holds b false]

theorem shrinkReturns :
    left? 0 (enter (shrink renew) 0 [trio 4,pairOf 10 11,index 1] limits 40) = some (stock 5 4 [holds 7 true]) ∧
    left? 1 (enter (shrink renew) 0 [trio 4,pairOf 10 11,index 1] limits 40) = some (.node .array [holds 10 true,gone]) ∧
    retired? (enter (shrink renew) 0 [trio 4,pairOf 10 11,index 1] limits 40) = some [11,8,9] ∧
    reason (enter (shrink renew) 0 [trio 4,pairOf 10 11,index 2] limits 40) = some .bounds := by decide +kernel

theorem shrinkInvalid :
    reason (enter (shrink forgetful) 0 [trio 4,pairOf 10 11,index 1] limits 40) = some .invalid := by decide +kernel

/-- The theorem for returns, applied to the run above: the last store has
    every box of the arguments exactly once. -/
theorem shrinkEnsures : ∃ out, enter (shrink renew) 0 [trio 4,pairOf 10 11,index 1] limits 40 = .success out ∧
    Ensures (shrink renew) 0 [trio 4,pairOf 10 11,index 1] limits 40 out ∧
    Lengths (shrink renew) (shrinkFn renew) [trio 4,pairOf 10 11,index 1] out := by
  have some := shrinkReturns.1
  cases run : enter (shrink renew) 0 [trio 4,pairOf 10 11,index 1] limits 40 with
  | rejected => rw [run] at some; cases some
  | success out =>
    obtain ⟨f,c,m,begins,_⟩ := opened run
    obtain rfl : f = shrinkFn renew := Option.some.inj (begins.2.1.symm.trans rfl)
    exact ⟨out,rfl,ensured run,lengths sureLend shrinkVerdicts.1 begins noDuty run⟩

#print axioms turnedRuns
#print axioms turnedReturns
#print axioms turnedInvalid
#print axioms shrinkRuns
#print axioms shrinkReturns
#print axioms shrinkInvalid
#print axioms shrinkEnsures
end Makoto.S1.Raw.Full.Calls.EntryExample
