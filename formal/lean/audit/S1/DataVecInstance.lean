import DataSliceInstance
import HeapRecords

/-! Programs with vectors that meet the premises, and programs that need them.
    The elements are optional boxes. The runs are evaluated by the kernel. -/
namespace Makoto.S1.Raw.Full.Calls.VecExample
open Schema Static Full.Example Static.Example Calls.Example LoanExample SliceExample
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

abbrev Stock : Ty := .Vec Holder
/-- A vector with the storage `i` and the capacity `c`. -/
def stock (i c : Nat) (xs : List Value) : Value := .node (.vec (some i) c) xs

/-- The declaration of an operation on elements of type `t`. -/
def opFn (t : Ty) (op : HeapOp) : Func :=
  match profile t op with
  | some (ms,ts,r) => {body (ms.zipIdx.map fun (m,i) => ⟨i,m⟩) r (ts.map (local' "x")) [] with
      body := none, intrinsic := some (.Heap op)}
  | none => body [] .Unit [] []

/-- The published declarations of the operations of this fragment have the
    form that the checker expects. -/
theorem recordsNative : ([HeapOp.VecNew,.VecPush,.VecRemove,.VecCapacity,.SliceSwap,.MemReplace].all fun op =>
    (Heap.Contracts.record Holder "x" op).any (native (several []))) = true ∧
    ((Heap.Contracts.record .Bool "x" .VecExtendFromSlice).any (native (several []))) = true ∧
    ((Heap.Contracts.record Holder "x" .VecExtendFromSlice).any (native (several []))) = false := by decide +kernel

/-! A push where the program has compared the length with the capacity. -/

def push (n : Nat) : Stmt := at' n (.Call none (.Fn 1) [.Mut ⟨2,[]⟩,.Value (.Move 1)] [])
def growCode (last : List Stmt) : Block := [at' 1 (.Let 2 (.Use (.Move 0))),at' 2 (.Let 3 (.Len ⟨2,[]⟩)),
  at' 3 (.Call (some 4) (.Fn 2) [.Shared ⟨2,[]⟩] []),at' 4 (.Let 5 (.Binary .Lt (.Copy 3) (.Copy 4)))] ++ last ++
  [at' 8 (.Return (some (.Move 2)))]
def growFn (last : List Stmt) : Func := body [⟨0,.Value⟩,⟨1,.Value⟩] Stock
  [local' "p" Stock,local' "x" Holder,mutable "v" Stock,temp 0 Size,temp 1 Size,temp 2 .Bool] (growCode last)
def growing (last : List Stmt) : Program := several [growFn last,opFn Holder .VecPush,opFn Holder .VecCapacity]
def grow : Program := growing [at' 5 (.If (.Copy 5) [push 6] [at' 7 (.Drop ⟨1,[]⟩)])]
/-- The same without the comparison. -/
def blind : Program := growing [push 6]

theorem growVerdicts : Calls.accepts places grow = true ∧ Calls.accepts sure grow = false ∧
    Calls.accepts places blind = true := by decide +kernel

theorem growRuns (n : Nat) :
    (∃ out, enter grow 0 [stock 5 2 [holds 7 true],holds 8 false] limits n = .success out) ∨
    ∃ why i ticks, enter grow 0 [stock 5 2 [holds 7 true],holds 8 false] limits n = .rejected why i ticks ∧ why ∈ known :=
  metRuns (n := 40) growVerdicts.1 rfl rfl (by decide +kernel) n

theorem growReturns :
    answer? (enter grow 0 [stock 5 2 [holds 7 true],holds 8 false] limits 40) = some (stock 5 2 [holds 7 true,holds 8 false]) ∧
    answer? (enter grow 0 [stock 5 1 [holds 7 true],holds 8 false] limits 40) = some (stock 5 1 [holds 7 true]) := by
  decide +kernel

/-- The store of the caller when it pushes. -/
def fullStore (c : Nat) : Store := ⟨[empty,holds 8 false,stock 5 c [holds 7 true],index 1,index c,bit (decide (1 < c))],[],[]⟩

/-- Without room the obligation is broken, and the call is ill-formed. -/
theorem fullInvalid : reason (enter blind 0 [stock 5 1 [holds 7 true],holds 8 false] limits 40) = some .invalid ∧
    ¬ Sound blind (growFn []) (opFn Holder .VecPush) (fullStore 1) [.Mut ⟨2,[]⟩,.Value (.Move 1)] ∧
    Sound blind (growFn []) (opFn Holder .VecPush) (fullStore 2) [.Mut ⟨2,[]⟩,.Value (.Move 1)] := by
  simp only [← dueIff]; decide +kernel

/-! An element that leaves the vector belongs to the caller. -/

def pickCode (keep : List Stmt) : Block := [at' 1 (.Let 2 (.Use (.Move 0))),at' 2 (.BoundsCheck 3 (.Copy 1) ⟨2,[]⟩),
  at' 3 (.Call (some 4) (.Fn 1) [.Mut ⟨2,[]⟩,.Value (.Copy 3)] [])] ++ keep ++ [at' 5 (.Return (some (.Move 4)))]
def pickFn (keep : List Stmt) : Func := body [⟨0,.Value⟩,⟨1,.Value⟩] Holder
  [local' "p" Stock,local' "i" Size,mutable "v" Stock,temp 0 Size,temp 1 Holder] (pickCode keep)
def pick (op : HeapOp) (keep : List Stmt) : Program := several [pickFn keep,opFn Holder op]

theorem pickVerdicts : Calls.accepts places (pick .VecRemove [at' 4 (.Drop ⟨2,[]⟩)]) = true ∧
    Calls.accepts places (pick .VecSwapRemove [at' 4 (.Drop ⟨2,[]⟩)]) = true ∧
    Calls.accepts places (pick .VecRemove []) = false := by decide +kernel

def trio (c : Nat) : Value := stock 5 c [holds 7 true,holds 8 false,holds 9 true]

theorem pickRuns (n : Nat) :
    (∃ out, enter (pick .VecRemove [at' 4 (.Drop ⟨2,[]⟩)]) 0 [trio 4,index 1] limits n = .success out) ∨
    ∃ why i ticks, enter (pick .VecRemove [at' 4 (.Drop ⟨2,[]⟩)]) 0 [trio 4,index 1] limits n = .rejected why i ticks ∧ why ∈ known :=
  metRuns (n := 40) pickVerdicts.1 rfl rfl (by decide +kernel) n

/-- What a return retires. -/
def retired? : Result → Option (List Nat)
  | .success out => some out.memory.live.store.retired
  | .rejected .. => none

theorem pickReturns :
    answer? (enter (pick .VecRemove [at' 4 (.Drop ⟨2,[]⟩)]) 0 [trio 4,index 1] limits 40) = some (holds 8 false) ∧
    retired? (enter (pick .VecRemove [at' 4 (.Drop ⟨2,[]⟩)]) 0 [trio 4,index 1] limits 40) = some [5,7,9] ∧
    retired? (enter (pick .VecSwapRemove [at' 4 (.Drop ⟨2,[]⟩)]) 0 [trio 4,index 0] limits 40) = some [5,9,8] := by decide +kernel

/-- A vector that is not dropped keeps its storage, also without elements. -/
theorem leakInvalid : reason (enter (pick .VecRemove []) 0 [stock 5 1 [holds 7 true],index 0] limits 40) = some .invalid := by
  decide +kernel

/-! A checked index holds while the vector keeps its length. -/

def heldCode (mid : List Stmt) : Block := [at' 1 (.Let 4 (.Use (.Move 0))),at' 2 (.BoundsCheck 5 (.Copy 2) ⟨4,[]⟩)] ++ mid ++
  [at' 7 (.VariantCheck ⟨4,[.Index 5]⟩ 1),at' 8 (.Drop ⟨4,[]⟩),at' 9 (.Return none)]
def heldFn (mid : List Stmt) : Func := body [⟨0,.Value⟩,⟨1,.Value⟩,⟨2,.Value⟩,⟨3,.Value⟩] .Unit
  [local' "p" Stock,local' "w" Stock,local' "i" Size,local' "j" Size,mutable "v" Stock,temp 0 Size,temp 1 Size] (heldCode mid)
/-- Shortens a vector to the length `n`. -/
def cutFn : Func := body [⟨0,.RefMut⟩,⟨1,.Value⟩] .Unit [local' "v" Stock,local' "n" Size]
  [at' 1 (.Call none (.Fn 1) [.Mut ⟨0,[]⟩,.Value (.Copy 1)] []),at' 2 (.Return none)]
def lookAll : Func := body [⟨0,.RefMut⟩] .Unit [local' "s" (.Slice Holder)] [at' 1 (.Return none)]
def held (mid : List Stmt) : Program := several [heldFn mid,opFn Holder .VecTruncate,cutFn,lookAll]

def dropW : Stmt := at' 3 (.Drop ⟨1,[]⟩)
/-- The vector becomes another one. -/
def swapped : List Stmt := [at' 3 (.Drop ⟨4,[]⟩),at' 4 (.Assign ⟨4,[]⟩ (.Move 1))]
/-- The same, and then a check of the index in local `k`. -/
def rechecked (k : Nat) : List Stmt := swapped ++ [at' 5 (.BoundsCheck 6 (.Copy k) ⟨4,[]⟩)]
/-- An operation or a function gets the whole vector. -/
def shortened (i : Nat) : List Stmt := [dropW,at' 4 (.Call none (.Fn i) [.Mut ⟨4,[]⟩,.Value (.Copy 3)] [])]
/-- A function gets the elements as a slice. -/
def visited : List Stmt := [dropW,at' 4 (.Call none (.Fn 3) [.Mut ⟨4,[]⟩] [])]

theorem heldVerdicts : Calls.accepts places (held [dropW]) = true ∧ Calls.accepts sure (held visited) = true ∧
    Calls.accepts places (held swapped) = false ∧ Calls.accepts places (held (rechecked 2)) = false ∧
    Calls.accepts places (held (rechecked 3)) = false ∧
    Calls.accepts places (held (shortened 1)) = false ∧ Calls.accepts places (held (shortened 2)) = false := by decide +kernel

theorem visitedRuns {v w i j : Value} (good : Admissible (held visited) (heldFn visited) [v,w,i,j]) (b : Budget) (n : Nat) :
    (∃ out, enter (held visited) 0 [v,w,i,j] b n = .success out) ∨
    ∃ why k ticks, enter (held visited) 0 [v,w,i,j] b n = .rejected why k ticks ∧ why ∈ known :=
  outcome sureLend heldVerdicts.2.1 rfl rfl good fun _ _ _ => noDuty

theorem visitedAdmits : Admissible (held visited) (heldFn visited) [trio 4,stock 6 1 [],index 1,index 0] :=
  (readyOk (fid := 0) (n := 40) (b := limits) (by decide +kernel) rfl).1

/-- The refused programs use an element that no longer exists. -/
theorem staleInvalid :
    reason (enter (held swapped) 0 [trio 4,stock 6 1 [holds 10 true],index 2,index 0] limits 40) = some .invalid ∧
    reason (enter (held (shortened 1)) 0 [trio 4,stock 6 1 [],index 2,index 1] limits 40) = some .invalid ∧
    reason (enter (held (shortened 2)) 0 [trio 4,stock 6 1 [],index 2,index 1] limits 40) = some .invalid := by decide +kernel

/-- A check of another index after the change does not make the old one valid. -/
theorem revivedInvalid :
    reason (enter (held (rechecked 3)) 0 [trio 4,stock 6 1 [holds 10 true],index 2,index 0] limits 40) = some .invalid := by
  decide +kernel

/-! A vector of vectors. An inner vector may change through another name of
    its element, or through a range that holds the element. -/

def nestCode (mid : List Stmt) : Block := [at' 1 (.Let 4 (.Use (.Move 0))),at' 2 (.BoundsCheck 5 (.Copy 1) ⟨4,[]⟩),
  at' 3 (.BoundsCheck 6 (.Copy 3) ⟨4,[.Index 5]⟩)] ++ mid ++
  [at' 7 (.VariantCheck ⟨4,[.Index 5,.Index 6]⟩ 1),at' 8 (.Drop ⟨4,[]⟩),at' 9 (.Return none)]
def nestFn (mid : List Stmt) : Func := body [⟨0,.Value⟩,⟨1,.Value⟩,⟨2,.Value⟩,⟨3,.Value⟩] .Unit
  [local' "p" (.Vec Stock),local' "i" Size,local' "j" Size,local' "k" Size,mutable "v" (.Vec Stock),
   temp 0 Size,temp 1 Size,temp 2 Size,temp 3 Size] (nestCode mid)
/-- Shortens the vector `n` of a row to the length `n`. -/
def clearFn : Func := body [⟨0,.RefMut⟩,⟨1,.Value⟩] .Unit [local' "s" (.Slice Stock),local' "n" Size,temp 0 Size]
  [at' 1 (.BoundsCheck 2 (.Copy 1) ⟨0,[]⟩),at' 2 (.Call none (.Fn 1) [.Mut ⟨0,[.Index 2]⟩,.Value (.Copy 1)] []),at' 3 (.Return none)]
def lookFn : Func := body [⟨0,.Ref⟩] .Unit [local' "v" Stock] [at' 1 (.Return none)]
def nest (mid : List Stmt) : Program := several [nestFn mid,opFn Holder .VecTruncate,clearFn,lookFn]

def otherName : Stmt := at' 4 (.BoundsCheck 7 (.Copy 2) ⟨4,[]⟩)
def shared : List Stmt := [otherName,at' 5 (.Call none (.Fn 3) [.Shared ⟨4,[.Index 7]⟩] [])]
def another : List Stmt := [otherName,at' 5 (.Call none (.Fn 1) [.Mut ⟨4,[.Index 7]⟩,.Value (.Copy 3)] [])]
def ranged : List Stmt := [at' 4 (.RangeCheck ⟨4,[]⟩ (.Copy 3) (.Copy 2) 7 8),
  at' 5 (.Call none (.Fn 2) [.Mut ⟨4,[.Range 7 8]⟩,.Value (.Copy 3)] [])]

theorem nestVerdicts : Calls.accepts sure (nest shared) = true ∧ Calls.accepts places (nest another) = false ∧
    Calls.accepts places (nest ranged) = false := by decide +kernel

def twice : Value := .node (.vec (some 4) 2) [stock 5 1 [holds 7 true],stock 6 1 [holds 8 true]]

theorem nestReturns : answer? (enter (nest shared) 0 [twice,index 0,index 0,index 0] limits 40) = some unit ∧
    retired? (enter (nest shared) 0 [twice,index 0,index 0,index 0] limits 40) = some [4,5,7,6,8] := by decide +kernel

/-- Both names mean the first vector. The range has one element. -/
theorem nestInvalid : reason (enter (nest another) 0 [twice,index 0,index 0,index 0] limits 40) = some .invalid ∧
    reason (enter (nest ranged) 0 [twice,index 0,index 1,index 0] limits 40) = some .invalid := by decide +kernel

#print axioms recordsNative
#print axioms growRuns
#print axioms growReturns
#print axioms fullInvalid
#print axioms pickRuns
#print axioms pickReturns
#print axioms leakInvalid
#print axioms visitedRuns
#print axioms staleInvalid
#print axioms revivedInvalid
#print axioms nestReturns
#print axioms nestInvalid
end Makoto.S1.Raw.Full.Calls.VecExample
