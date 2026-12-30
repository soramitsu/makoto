import HostHeapExportResume

/-! Exercise every denial pattern for three simultaneously live options.
    The public functions export different allocations. The last function
    reuses the released slot of an earlier draw. -/
open Makoto.S1 Schema Raw Full SharedHeap HostReserve.Shared.Export
set_option autoImplicit false
set_option maxRecDepth 8192

private def failCase {α : Type} (msg : String) : IO α := throw (IO.userError msg)
private def span : Schema.Span := ⟨0,0,0⟩
private def iface : Interface := ⟨.Box (.Int .I64),"Box<i64>"⟩
private def optionTy : Schema.Ty := .Option (.Shared iface.ty)
private def releaseAt (d : Nat) : StmtKind := .Drop ⟨d,[]⟩

private def route (fid : Nat) : List StmtKind :=
  let head := [make 3 0 2,make 4 0 0]
  let prefix3 := head ++ [make 5 0 1]
  match fid with
  | 1 => prefix3 ++ [releaseAt 4,releaseAt 5,leave 3]
  | 2 => prefix3 ++ [releaseAt 3,releaseAt 5,leave 4]
  | 3 => prefix3 ++ [releaseAt 4,releaseAt 3,leave 5]
  | _ => head ++ [releaseAt 3,make 3 0 1,releaseAt 4,leave 3]

private def change (code : List StmtKind) : Nat → List StmtKind
  | 1 => code.set 0 (.Call (some 3) (.Fn 0) [.Value (.Copy 2)] [])
  | 2 => code.set 1 (make 4 0 2)
  | 3 => code.set 1 (make 3 0 0)
  | 4 => code.set 3 (releaseAt 2)
  | 5 => code.set 4 (releaseAt 4)
  | 6 => code.set 5 (leave 4)
  | 7 => code.set 5 (.Return (some (.Copy 3)))
  | 8 => code.set 0 (make 3 1 2)
  | 9 => code.set 1 (make 4 99 0)
  | 10 => code.eraseIdx 4
  | 11 => [make 3 0 2,leave 3]
  | 12 => code ++ [releaseAt 3]
  | _ => code

private def wrapper (fid edit : Nat) : Func :=
  let code := (change (route fid) edit).zipIdx.map fun x => Stmt.mk x.1 x.2 span
  let types := [iface.ty,iface.ty,iface.ty,optionTy,optionTy,optionTy]
  let locals := types.zipIdx.map fun x => LocalDecl.mk (.Temp x.2) x.1 false false span
  let f : Func := ⟨⟨"export",s!"public{fid}"⟩,true,false,false,false,[],
    [⟨0,.Value⟩,⟨1,.Value⟩,⟨2,.Value⟩],optionTy,locals,[],[],none,[],[.Alloc],
    some code,none,false,span⟩
  match edit with
  | 13 => {f with ret := .Unit}
  | 14 => {f with effects := []}
  | 15 => {f with params := []}
  | 16 => {f with params := f.params.modify 1 (fun q => {q with mode := .Ref})}
  | 17 => {f with locals := f.locals.modify 3 (fun x => {x with ty := .Shared iface.ty})}
  | 18 => {f with locals := f.locals.modify 0 (fun x => {x with ghost := true})}
  | 19 => {f with requires := [⟨⟨.Bool false,.Bool,span⟩,.Inline,span⟩]}
  | 20 => {f with ensures := [⟨⟨.Bool false,.Bool,span⟩,.Inline,span⟩]}
  | _ => f

private def program (decl : Func) (edit : Nat) : Schema.Program :=
  let op := if edit == 21 then {decl with ensures := []} else decl
  let more := if edit == 22 then [{wrapper 5 0 with body := none}] else []
  ⟨"export",["src/main.mkt"],[],[],[],[],[op,wrapper 1 edit,wrapper 2 0,wrapper 3 0,wrapper 4 0] ++
    more,[],none⟩

private def bytes (p : Schema.Program) : IO (List UInt8) := do
  let some (n,w) := Windows.CoreBytes.encode 512 (Schema.encode p) | failCase "encoding"
  return (List.range n).map fun j => (w >>> (8*j)).toUInt8


private def oracle (mask i : Nat) := ((mask >>> (i-41)) % 2) == 1
private def prior (mask n : Nat) := ((List.range n).filter fun k => oracle mask (41+k)).length

private def roots : Nat → List (List Nat)
  | 1 => [[3],[4,3],[5,4,3],[5,3],[3],[]]
  | 2 => [[3],[4,3],[5,4,3],[5,4],[4],[]]
  | 3 => [[3],[4,3],[5,4,3],[5,3],[5],[]]
  | _ => [[3],[4,3],[4],[3,4],[3],[]]

private def payload := [boxed 57 (number (-(2^63 : Int)) .I64),boxed 17 (number 5 .I64),
  boxed 101 (number 33 .I64)]
private def request (fid steps depth fuel : Nat) : HostReserve.VC.Input :=
  ⟨fid,payload,⟨steps,depth⟩,fuel,41,Effects.World.finite [],Calls.noInput⟩

private def exercise (bs : List UInt8) (p : Schema.Program) (fid : Nat) : IO Unit := do
  let some f := p.fns[fid]? | failCase "missing function"
  let some (label,n) := check p f iface | failCase "missing label"
  let draw := min 2 (fid-1)
  let src := (draw + 2) % 3
  let some x := payload[src]? | failCase "missing argument"
  unless n == 3 && label.draw == draw && label.src == src && label.callee == 0 &&
      label.dst == (if fid == 4 then 3 else 3+draw) do failCase "wrong label"
  for mask in List.range 8 do
    let o := oracle mask
    let q := request fid 6 1 6
    let .success out := entry bs iface q o | failCase s!"entry {fid} {mask}"
    let grants := prior mask 3
    let id := 102 + prior mask draw
    match out.value,o (41+draw) with
    | some cell,true => unless cell.id == id && cell.value == x do failCase "wrong output"
    | none,false => pure ()
    | _,_ => failCase "wrong response"
    let mem := out.memory
    unless out.state.ticks == 6 && out.history.map State.roots == roots fid &&
        mem.data.next == 44 && mem.data.stock == List.range' (102+grants) (6-grants) &&
        mem.cells.isEmpty && mem.data.store.ids.isEmpty &&
        (owners out.value ++ mem.books).mergeSort == [17,57,101] ++ List.range' 102 6 do
      failCase s!"history {fid} {mask}"
    let caller := receive f 5 out
    let some t := effect p f iface o caller (releaseAt 5) | failCase "external drop"
    unless caller.roots == [5] && t.cells.isEmpty && t.data.next == 44 &&
        t.data.stock == mem.data.stock && t.data.store.retired == owners out.value ++
        mem.data.store.retired && t.books.mergeSort == [17,57,101] ++ List.range' 102 6 &&
        (effect p f iface o t (releaseAt 5)).isNone do failCase "repeated drop"
    for cut in [request fid 6 0 6,request fid 5 1 6,request fid 6 1 5] do
      let .rejected .limit .. := enter p iface cut o | failCase "resource limit"

def main : IO Unit := do
  let some decl := Heap.Contracts.record iface.ty iface.spelling .SharedTryNew | failCase "decl"
  let bs ← bytes (program decl 0)
  let some p := verify bs iface | failCase "positive"
  for fid in List.range' 1 4 do exercise bs p fid
  for edit in List.range' 1 22 do
    let changed ← bytes (program decl edit)
    unless (decodeAll changed).isSome do failCase s!"undecodable edit {edit}"
    if (verify changed iface).isSome then failCase s!"accepted edit {edit}"
  if (verify bs {iface with spelling := "Box<u64>"}).isSome ||
      (verify bs.dropLast iface).isSome || (verify (bs ++ [0]) iface).isSome then
    failCase "spelling or byte edit"
  let q := request 1 6 1 6
  for args in [payload.set 1 (boxed 57 (number 1 .I64)),payload.set 0 (number 7 .I64),
      payload.tail] do
    let .rejected .invalid .. := entry bs iface {q with args} (oracle 7) | failCase "bad owner or type"
  IO.println "Four public Shared returns, 32 oracle paths and 96 resource limits."
  IO.println "Every imported result dropped exactly once. Repeated drops rejected."
  IO.println "22 decoded edits, one interface edit, two byte edits and three invalid inputs rejected."
