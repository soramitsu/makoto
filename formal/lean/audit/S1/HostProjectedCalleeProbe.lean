import HostProjectedCalleeAdmission
import HeapRecords

/-! A move and a reordered call precede an exclusive loan.
    The innermost call reserves on a nested row. Both callers inspect
    the restored row again, using runtime indices. -/
open Makoto.S1 Schema Raw Full HostReserve.Projected
set_option autoImplicit false
set_option maxRecDepth 8192

private def failAt {α : Type} (msg : String) : IO α := throw (IO.userError msg)
private def sp : Schema.Span := ⟨0,0,0⟩
private def word : Schema.Ty := .Int .I64
private def cell : Schema.Ty := .Vec word
private def row : Schema.Ty := .Vec cell
private def rows : Schema.Ty := .Vec row
private def size : Schema.Ty := .Int .Usize
private def ids := [1,2,3]

private def slots (types : List Schema.Ty) : List LocalDecl :=
  types.zipIdx.map fun x => LocalDecl.mk (.Temp x.2) x.1 false (x.2 == 4 && decide (x.1 = rows)) sp

private def viewOf (v : Spec) (ty : Schema.Ty) : Spec := ⟨.View v,.Seq ty,sp⟩
private def slot (i : Nat) : Spec := ⟨.Lift ⟨.Local i,size,sp⟩,.MathInt,sp⟩
private def guardAt (i : Nat) (xs : Spec) : Clause :=
  ⟨⟨.Binary .Lt (slot i) ⟨.SeqLen xs,.MathInt,sp⟩,.Bool,sp⟩,.Inline,sp⟩

private def limits (i : Nat) : List Clause :=
  let xs := viewOf ⟨.Local i,rows,sp⟩ row
  let ys := viewOf ⟨.SeqIndex xs (slot (i+1)),row,sp⟩ cell
  [guardAt (i+1) xs,guardAt (i+2) ys]

private def promises (i : Nat) : List Clause :=
  let original : Spec := ⟨.Old ⟨.Local i,rows,sp⟩,rows,sp⟩
  let current : Spec := ⟨.Result,rows,sp⟩
  [⟨⟨.Binary .Eq (viewOf current row) (viewOf original row),.Bool,sp⟩,.Inline,sp⟩]

private def readPair (i j localId first : Nat) : Block :=
  [⟨.BoundsCheck 6 (.Copy i) ⟨localId,[]⟩,first,sp⟩,
   ⟨.BoundsCheck 7 (.Copy j) ⟨localId,[.Index 6]⟩,first+1,sp⟩]

private def caller (edit : Nat) : Func :=
  let decl := slots [rows,size,size,size,rows,rows,size,size]
  let args := [Arg.Value (.Copy 3),.Value (.Move 4),.Value (.Copy 1),
    .Value (.Copy (if edit == 1 then 3 else 2))]
  let code : Block := [⟨.Let 4 (.Use (.Move 0)),0,sp⟩,
    ⟨.Call (some 5) (.Fn 2) args [],1,sp⟩] ++
    readPair 1 (if edit == 2 then 3 else 2) 5 2 ++ [⟨.Return (some (.Move 5)),4,sp⟩]
  ⟨⟨"calls","outer"⟩,true,false,false,false,[],(List.range 4).map (⟨·,.Value⟩),
    rows,decl,limits 0,promises 0,none,[],[.Alloc],some code,none,false,sp⟩

private def middle (edit : Nat) : Func :=
  let decl := slots [size,rows,size,size,rows,size,size,size]
  let args := [Arg.Mut ⟨4,[]⟩,.Value (.Copy 2),.Shared ⟨if edit == 3 then 0 else 3,[]⟩,
    .Value (.Copy 0)]
  let code : Block := [⟨.Let 4 (.Use (.Move 1)),10,sp⟩,
    ⟨.Call (some 5) (.Fn 3) args [],11,sp⟩] ++
    readPair 2 (if edit == 4 then 0 else 5) 4 12 ++ [⟨.Return (some (.Move 4)),14,sp⟩]
  ⟨⟨"calls","middle"⟩,true,false,false,false,[],(List.range 4).map (⟨·,.Value⟩),
    rows,decl,limits 1,promises 1,none,[],[.Alloc],some code,none,false,sp⟩

private def helper (edit : Nat) : Func :=
  let decl := slots [rows,size,size,size,.Bool,.Bool,size,size]
  let code : Block := readPair 1 (if edit == 5 then 3 else 2) 0 20 ++
    [⟨.Call (some 4) (.Fn 0) [.Mut ⟨0,[.Index 6,.Index 7]⟩,.Value (.Copy 3)] [],22,sp⟩,
     ⟨.Return (some (.Copy (if edit == 6 then 3 else 2))),23,sp⟩]
  let claim : Spec := ⟨.Binary .Eq ⟨.Result,size,sp⟩
    ⟨.Local (if edit == 7 then 3 else 2),size,sp⟩,.Bool,sp⟩
  ⟨⟨"calls","reserve"⟩,true,false,false,false,[],
    [⟨0,.RefMut⟩,⟨1,.Value⟩,⟨2,.Ref⟩,⟨3,.Value⟩],
    size,decl,limits 0,[⟨claim,.Inline,sp⟩],none,[],[.Alloc],some code,none,false,sp⟩

private def bytes (op : Func) (edit : Nat) : IO (List UInt8) := do
  let p : Schema.Program :=
    ⟨"calls",["src/main.mkt"],[],[],[],[],[op,caller edit,middle edit,helper edit],[],some 1⟩
  let some (n,w) := Windows.CoreBytes.encode 512 (Schema.encode p) | failAt "encode"
  return (List.range n).map fun j => (w >>> (8*j)).toUInt8

private def obs : HostBox.Obs := fun _ _ => []
private def values (picked : Nat) : Full.Value :=
  let child := fun i : Nat =>
    Full.Value.node (if picked == i then .vec (some 14) 24 else .vec (some i) 2)
      [number i .I64]
  .node (.vec (some 1) 5) [.node (.vec (some 2) 7) [child 10,child 11,child 12],
    .node (.vec (some 3) 3) [child 13]]

private def input (r i j n : Nat) (grant : Bool) : HostBox.Request obs :=
  ⟨1,[values 0,number i .Usize,number j .Usize,number n .Usize],⟨r,r+1⟩,r,
    fun _ => grant,17,(fun _ a => Host.fallback obs a.call a.initial),
    Effects.World.finite [],Calls.noInput⟩

def main : IO Unit := do
  let some op := Heap.Contracts.record word "i64" .VecTryReserve | failAt "intrinsic"
  let bs ← bytes op 0
  for (i,cost,path) in [(1,14,Post.Path.mk 4 0),(2,9,⟨14,1⟩),(3,4,⟨23,2⟩)] do
    let some (_,f,_,r,paths) := Callee.emit bs i ids 16 32 | failAt s!"no coverage {i}"
    unless Post.accepts f 12 paths && r == cost && paths == [path] do failAt s!"bad equations {i}"
  let some p := Callee.verify bs 16 32 12 | failAt "table"
  let some (_,r,_) := Callee.packet bs p 16 32 12 1 | failAt "caller"
  if (Rows.verify bs 1 ids 16 32).isSome then failAt "old tracker"
  let sample := input r 0 1 23 false
  let some _ := Callee.qualify bs sample 16 32 12 | failAt "admission"
  let .success _ := HostReserve.Projected.entry bs sample | failAt "byte run"
  for (i,j,k) in [(0,0,10),(0,1,11),(0,2,12),(1,0,13)] do
    for n in [1,23,18446744073709551615] do
      for grant in [false,true] do
        let a := input r i j n grant
        let .success out := HostReserve.Projected.enter p a | failAt "execution"
        let grow := n == 23 && grant
        unless out.value == values (if grow then k else 0) && out.history.length == r &&
            out.memory.next == (if n == 23 then 18 else 17) &&
            Calls.engine.books out.memory.host.calls == (if grow then [k] else []) do
          failAt "content or ledger"
  for (i,j,site) in [(2,0,20),(1,1,21),(0,3,21),(0,18446744073709551615,21)] do
    let bad := input r i j 23 true
    if (Callee.qualify bs bad 16 32 12).isSome then failAt "unguarded index"
    let .rejected .bounds hit _ := HostReserve.Projected.enter p bad | failAt "no index fault"
    unless hit == site do failAt "wrong site"
  for (edit,site) in [(1,21),(2,3),(3,21),(4,13),(5,21),(6,13)] do
    let bad ← bytes op edit
    let some _ := Controls.measure bad 1 ids 16 32 | failAt "lost static check"
    if (Callee.emit bad 1 ids 16 32).isSome then failAt s!"accepted faulty call {edit}"
    let .rejected .bounds hit _ := HostReserve.Projected.entry bad sample | failAt "lost fault"
    unless hit == site do failAt s!"edit {edit} stopped at {hit}"
  let altered ← bytes op 7
  let some (_,f,_,_,paths) := Callee.emit altered 3 ids 16 32 | failAt "lost callee"
  if Post.accepts f 12 paths || (Callee.verify altered 16 32 12).isSome then
    failAt "false callee postcondition"
  let .success out := HostReserve.Projected.entry altered {sample with fid := 3} | failAt "callee"
  unless out.value == number 1 .Usize && out.value != number 23 .Usize do failAt "counterexample"
  for short in [{sample with fuel := r-1},{sample with budget := ⟨r,2⟩},
      {sample with budget := ⟨0,r+1⟩}] do
    if (Callee.qualify bs short 16 32 12).isSome then failAt "short budget"
    let .rejected .limit .. := HostReserve.Projected.enter p short | failAt "no resource stop"
    pure ()
  if (Callee.verify bs.dropLast 16 32 12).isSome then failAt "malformed bytes"
  IO.println "24 dynamic reservations checked across two user calls with moves and both loan modes."
  IO.println "Rejected six faulty calls, a false postcondition, four invalid indices, three short budgets and truncation."
