import HostProjectedGoalAdmission
import HeapRecords

/-! Decode a package with two executable declarations. A runtime index
    selects the backing store, which may be grown or refused twice. The
    second function checks that obligations belong to the correct body. -/
open Makoto.S1 Schema Raw Full HostReserve.Projected
set_option autoImplicit false
set_option maxRecDepth 8192

private def failAt {α : Type} (msg : String) : IO α := throw (IO.userError msg)
private def sp : Schema.Span := ⟨0,0,0⟩
private def word : Schema.Ty := .Int .I64
private def row : Schema.Ty := .Vec word
private def rows : Schema.Ty := .Vec row
private def size : Schema.Ty := .Int .Usize
private def ids := [1,2]
private def clause (prop : Spec) : Clause := ⟨prop,.Inline,sp⟩
private def eq (x y : Spec) : Spec := ⟨.Binary .Eq x y,.Bool,sp⟩
private def lengthOf (x : Spec) : Spec := ⟨.SeqLen x,.MathInt,sp⟩
private def old : Spec := ⟨.Old ⟨.View ⟨.Local 0,rows,sp⟩,.Seq row,sp⟩,.Seq row,sp⟩
private def result : Spec := ⟨.View ⟨.Result,rows,sp⟩,.Seq row,sp⟩
private def guardIndex : Clause :=
  let i : Spec := ⟨.Lift ⟨.Local 1,size,sp⟩,.MathInt,sp⟩
  let xs : Spec := ⟨.View ⟨.Local 0,rows,sp⟩,.Seq row,sp⟩
  clause ⟨.Binary .Lt i (lengthOf xs),.Bool,sp⟩

private def goals (edit : Nat) : List Clause :=
  let zero : Spec := ⟨.Int "0",.MathInt,sp⟩
  let binder : Binder := ⟨5,"i",.MathInt,some (zero,lengthOf result)⟩
  let atI : Spec := ⟨.Bound 5,.MathInt,sp⟩
  let left : Spec := ⟨.SeqIndex result atI,row,sp⟩
  let right : Spec := ⟨.SeqIndex old (if edit == 1 then zero else atI),row,sp⟩
  let lhs := lengthOf result
  let rhs := if edit == 2 then zero else lengthOf old
  let both : Spec := ⟨.Binary .And (eq result old) (eq lhs rhs),.Bool,sp⟩
  [clause both,clause ⟨.Forall [binder] (eq left right),.Bool,sp⟩] ++
    (if edit == 3 then [clause ⟨.Bool false,.Bool,sp⟩] else [])

private def identity (edit : Nat) : Func :=
  let locals := [0,1].map fun i => LocalDecl.mk (.Temp i) size false false sp
  let result : Spec := ⟨.Result,size,sp⟩
  let arg : Spec := ⟨.Local (if edit == 4 then 1 else 0),size,sp⟩
  let code : Block := [⟨.Return (some (.Copy (if edit == 5 then 1 else 0))),13,sp⟩]
  ⟨⟨"post","first"⟩,true,false,false,false,[],[⟨0,.Value⟩,⟨1,.Value⟩],
    size,locals,[],[clause (eq result arg)],none,[],[],some code,none,false,sp⟩

private def caller (edit : Nat) : Func :=
  let types : List Schema.Ty := [rows,size,size,.Bool,rows,size,.Bool,.Bool,.Bool,size]
  let locals := types.zipIdx.map fun x => LocalDecl.mk (.Temp x.2) x.1 false (x.2 == 4) sp
  let reserve := fun dst ticket site => Stmt.mk
    (.Call (some dst) (.Fn 0) [.Mut ⟨4,[.Index ticket]⟩,.Value (.Copy 2)] []) site sp
  let retry : Block :=
    [⟨.BoundsCheck 9 (.Copy (if edit == 6 then 2 else 1)) ⟨4,[]⟩,6,sp⟩,reserve 8 9 7]
  let body : Block := [⟨.BoundsCheck 5 (.Copy 1) ⟨4,[]⟩,3,sp⟩,
    reserve 7 5 4,⟨.If (.Copy 7) [] retry,5,sp⟩,
    ⟨.Let 6 (.Use (.Const (.Bool (edit == 7)))),8,sp⟩]
  let code : Block := [⟨.Let 4 (.Use (.Move 0)),0,sp⟩,⟨.Let 6 (.Use (.Copy 3)),1,sp⟩,
    ⟨.While [] (.Copy 6) [] [] body false,2,sp⟩,⟨.Return (some (.Move 4)),9,sp⟩]
  ⟨⟨"post","grow"⟩,true,false,false,false,[],(List.range 4).map (⟨·,.Value⟩),
    rows,locals,[guardIndex],goals edit,none,[],[.Alloc],some code,none,false,sp⟩

private def bytes (op : Func) (edit : Nat) : IO (List UInt8) := do
  let p : Schema.Program :=
    ⟨"post",["src/main.mkt"],[],[],[],[],[op,caller edit,identity edit],[],some 1⟩
  let some (n,w) := Windows.CoreBytes.encode 512 (Schema.encode p) | failAt "encode"
  return (List.range n).map fun j => (w >>> (8*j)).toUInt8

private def obs : HostBox.Obs := fun _ _ => []
private def values (len i : Nat) (grow : Bool) : Full.Value :=
  let child := fun k =>
    let replace := grow && k == i
    Full.Value.node (if replace then .vec (some (10+len)) 24 else .vec (some (10+k)) 2)
      [number (k+7) .I64]
  .node (.vec (some 1) (len+3)) ((List.range len).map child)

private def request (r len i n : Nat) (loop grant again : Bool) : HostBox.Request obs :=
  ⟨1,[values len i false,number i .Usize,number n .Usize,bit loop],⟨r,r+1⟩,r,
    fun k => if k == 17 then grant else again,17,(fun _ a => Host.fallback obs a.call a.initial),
    Effects.World.finite [],Calls.noInput⟩

def main : IO Unit := do
  let some op := Heap.Contracts.record word "i64" .VecTryReserve | failAt "intrinsic"
  let bs ← bytes op 0
  let some (_,f,_,r,paths) := Post.emit bs 1 ids 16 24 | failAt "no origins"
  unless r == 19 && paths == List.replicate 3 ⟨9,0⟩ && (Post.questions f paths).length == 6 do
    failAt "lost a path"
  let some p := Post.verify bs 16 r 12 | failAt "no package"
  let some (_,g,_,_,ys) := Post.emit bs 2 ids 16 r | failAt "second body"
  unless Post.bodies p == ids && ys == [⟨13,0⟩] && (Post.questions g ys).length == 1 do
    failAt "second equation"
  let sample := request r 3 1 23 true false false
  let some _ := Post.qualify bs sample 16 r 12 | failAt "valid admission"
  let .success full := HostReserve.Projected.entry bs sample | failAt "retry"
  unless full.history.length == r do failAt "price not reached"
  for bad in [{sample with fuel := r-1},{sample with budget := ⟨full.state.ticks-1,r+1⟩},
      {sample with budget := ⟨r,0⟩}] do
    if (Post.qualify bs bad 16 r 12).isSome then failAt "short budget"
    let .rejected .limit .. := HostReserve.Projected.entry bs bad | failAt "expected limit"
    pure ()
  for (len,i) in [(0,0),(3,3),(3,18446744073709551615)] do
    let bad := request r len i 23 true false false
    if (Post.qualify bs bad 16 r 12).isSome then failAt "index guard"
    let .rejected .bounds 3 _ := HostReserve.Projected.entry bs bad | failAt "bad index"
    pure ()
  for (len,i) in [(1,0),(5,3),(8,7)] do
    for n in [1,23,18446744073709551615] do
      for loop in [false,true] do
        for grant in [false,true] do
          for again in [false,true] do
            let a := request r len i n loop grant again
            let .success out := HostReserve.Projected.entry bs a | failAt "execution"
            let ask := loop && n == 23
            let grow := ask && (grant || again)
            let draws := if ask then (if grant then 1 else 2) else 0
            unless out.value == values len i grow && out.memory.next == 17+draws &&
                Calls.engine.books out.memory.host.calls == (if grow then [10+i] else []) do
              failAt "changed payload or owners"
  for edit in [1,2,3,4,5,6,7] do
    let bad ← bytes op edit
    if (Post.verify bad 16 24 12).isSome then failAt s!"bad edit {edit}"
    if edit ≤ 5 then
      let fid := if edit ≤ 3 then 1 else 2
      let some (_,g,_,_,xs) := Post.emit bad fid ids 16 24 | failAt "lost source check"
      if Post.accepts g 12 xs then failAt "accepted bad postcondition"
  let wrong ← bytes op 5
  let inputs := {sample with fid := 2,args := [number 4 .Usize,number 71 .Usize]}
  let .success before := HostReserve.Projected.entry bs inputs | failAt "first parameter"
  let .success after := HostReserve.Projected.entry wrong inputs | failAt "second parameter"
  unless before.value == number 4 .Usize && after.value == number 71 .Usize do
    failAt "missing counterexample"
  for bad in [bs.dropLast,bs ++ [10]] do
    if (Post.verify bad 16 24 12).isSome then failAt "malformed bytes"
  for (d,n,m) in [(1,24,12),(16,r-1,12),(16,24,2)] do
    if (Post.verify bs d n m).isSome then failAt "exhausted search"
  IO.println "Seven projected return equations discharged and 72 executions checked."
  IO.println "Rejected seven Core edits, two byte edits, three bad indices, three short budgets and three short searches."
