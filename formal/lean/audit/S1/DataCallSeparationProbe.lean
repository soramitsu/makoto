import DataCallClauses

/-! Exhaust the indices and half-open intervals of a four-element caller
    array. Compare the generated closed terms and the call machine's test
    with direct set intersection. Exercise the published heap clauses at
    the last admissible position and the first inadmissible one. -/
open Makoto.S1 Schema Raw.Full Calls Goal

set_option autoImplicit false

private def failProbe {α : Type} (msg : String) : IO α := throw (IO.userError msg)

private def localDecl (i : Nat) (ty : Ty) : LocalDecl := ⟨.Temp i,ty,false,false,⟨0,0,0⟩⟩

private def byte := Ty.Int .U8
private def root : Value := .node .array (List.replicate 4 (number 0 .U8))

private def caller : Func :=
  ⟨⟨"probe","loans"⟩,false,false,false,false,[],[],.Unit,
    (List.range 4).map (fun i => localDecl i (.Int .Usize)) ++ [localDecl 4 (.Array byte 4)],
    [],[],none,[],[],some [],none,false,⟨0,0,0⟩⟩

private def symbolic (ns : List Nat) : Sym :=
  {cur := ns.map (fun i => some (.int i)) ++ [none]}

private def store (ns : List Nat) : Store :=
  {locals := ns.map (fun (i : Nat) => number i .Usize) ++ [root]}

/-- The closed comparison fragment of the three separation formulas.
    Reject an unexpected subterm even if the other disjunct holds. -/
private def testTerm : Term → Option Bool
  | .bin .ne (.int a) (.int b) => some (a != b)
  | .bin .eq (.int a) (.int b) => some (a == b)
  | .bin .lt (.int a) (.int b) => some (decide (a < b))
  | .bin .le (.int a) (.int b) => some (decide (a ≤ b))
  | .bin .or x y => do
    let a ← testTerm x
    let b ← testTerm y
    return a || b
  | _ => none

private theorem interpreted [Meaning] {p : Program} {ρ : Valuation} {t : Term} {b : Bool}
    (ok : testTerm t = some b) : t.holds p ρ ↔ b = true := by
  induction t using testTerm.induct generalizing b with
  | case1 a b | case2 a b | case3 a b | case4 a b =>
    simp only [testTerm,Option.some.injEq] at ok
    subst ok
    simp [Image.int,Image.num]
  | case5 x y ihx ihy =>
    simp only [testTerm,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨_,left,_,right,rfl⟩ := ok
    simp only [Term.holdsOr,ihx left,ihy right,Bool.or_eq_true]
  | case6 => simp_all [testTerm]

private def compareLoans (ns : List Nat) (args : List Arg) (rows : Nat) (apart : Bool) : IO Unit := do
  for order in [args,args.reverse] do
    let some ts := Separation.generate caller (symbolic ns) order | failProbe "missing separation"
    let some results := ts.mapM testTerm | failProbe "unexpected term"
    unless results.length == rows && results.all id == apart && owed (store ns) order == apart do
      failProbe s!"disjointness mismatch at {ns} with {rows} rows"

private def runLoans : IO Unit := do
  let positions := List.range 4
  let limits := List.range 5
  let ranges := limits.flatMap fun a => (limits.drop a).map fun b => (a,b,List.range' a (b-a))
  let mut count := 0
  for i in positions do
    for j in positions do
      let args : List Arg := [.Mut ⟨4,[.Index 0]⟩,.Shared ⟨4,[.Index 1]⟩]
      compareLoans [i,j,0,0] args 1 (i != j)
      count := count + 2
      for k in positions do
        compareLoans [i,j,k,0] (args ++ [.Mut ⟨4,[.Index 2]⟩]) 3 (i != j && i != k && j != k)
        count := count + 2
    for (a,b,xs) in ranges do
      compareLoans [i,a,b,0] [.Mut ⟨4,[.Index 0]⟩,.Mut ⟨4,[.Range 1 2]⟩] 1 (!xs.contains i)
      count := count + 2
  for (a,b,xs) in ranges do
    for (c,d,ys) in ranges do
      compareLoans [a,b,c,d] [.Mut ⟨4,[.Range 0 1]⟩,.Shared ⟨4,[.Range 2 3]⟩]
        1 (xs.all fun x => !ys.contains x)
      count := count + 2
  let σ := symbolic [0,1,2,3]
  let args : List Arg := [.Mut ⟨4,[.Index 0]⟩,.Shared ⟨4,[.Index 1]⟩]
  let wrong := {caller with locals := caller.locals.set 1 (localDecl 1 (.Int .U64))}
  let missing := {σ with cur := σ.cur.set 0 none}
  if (Separation.generate wrong σ args).isSome ||
      (Separation.generate caller missing args).isSome ||
      (Separation.generate caller σ [.Mut ⟨4,[]⟩,.Shared ⟨4,[.Index 1]⟩]).isSome ||
      (Separation.generate caller σ [.Mut ⟨4,[.Index 0]⟩,.Shared ⟨4,[.Index 0]⟩]).isSome ||
      (Separation.generate caller σ [.Mut ⟨0,[]⟩,.Shared ⟨4,[.Index 0]⟩]).isSome then
    failProbe "malformed loan accepted"
  compareLoans [0,0,0,0] [.Shared ⟨4,[]⟩,.Shared ⟨4,[.Index 1]⟩] 0 true
  IO.println s!"Separation: {count} loan orders, 2 shared overlaps, 5 malformed calls rejected."

/-- Use the actual argument interpretation of both sides of each clause. -/
private def testClause (c : Heap.Contracts.Context Value) (cl : Clause) : Option Bool := do
  let .Binary op x y := cl.prop.kind | none
  let .num i := Heap.Contracts.eval 11 c x | none
  let .num j := Heap.Contracts.eval 11 c y | none
  match op with
  | .Lt => return decide (i < j)
  | .Le => return decide (i ≤ j)
  | _ => none

private theorem interpretedClause {c : Heap.Contracts.Context Value} {cl : Clause} {b : Bool}
    (ok : testClause c cl = some b) : Heap.Contracts.holds 12 c cl.prop ↔ b = true := by
  unfold testClause at ok
  split at ok <;> try contradiction
  rename_i op x y shape
  split at ok <;> try contradiction
  rename_i i left
  split at ok <;> try contradiction
  rename_i j right
  cases op <;> try contradiction
  all_goals
    simp only [Option.pure_def,Option.some.injEq] at ok
    subst ok
    simp [Heap.Contracts.holds,shape,left,right,Heap.Contracts.compare]

private def checkHeap (op : HeapOp) (vs : List Value) (rows : Nat) (expected : Bool) : IO Unit := do
  let some f := Heap.Contracts.record byte "u8" op | failProbe "missing heap declaration"
  let some c := request op vs | failProbe "missing heap request"
  let some tests := f.requires.mapM (testClause (Heap.Contracts.entry c)) | failProbe "bad heap clause"
  unless demands op && tests.length == rows && tests.all id == expected &&
      permits op vs == expected && (operate op vs).isSome == expected do
    failProbe "heap precondition mismatch"

def main : IO Unit := do
  runLoans
  let x := number 7 .U8
  let xs := [x,x]
  let spare := Value.node (.vec (some 0) 3) xs
  let full := Value.node (.vec (some 0) 2) xs
  let ys := Value.node .array [x]
  let good := number 1 .Usize
  let bad := number 2 .Usize
  checkHeap .VecPush [spare,x] 1 true
  checkHeap .VecPush [full,x] 1 false
  checkHeap .VecRemove [full,good] 1 true
  checkHeap .VecRemove [full,bad] 1 false
  checkHeap .VecExtendFromSlice [spare,ys] 1 true
  checkHeap .VecExtendFromSlice [full,ys] 1 false
  let slice := Value.node .array xs
  checkHeap .SliceSwap [slice,good,number 0 .Usize] 2 true
  checkHeap .SliceSwap [slice,bad,good] 2 false
  checkHeap .SliceSwap [slice,good,bad] 2 false
  for op in [HeapOp.VecInsert,.VecSwapRemove] do
    unless demands op && (Heap.Contracts.record byte "u8" op).isNone do failProbe "unexpected heap record"
  IO.println "Heap clauses: 4 permitted, 5 refused, 2 operations without published records."
