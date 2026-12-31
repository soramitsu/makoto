import HostHeapConsumePackage

/-! Decode two public consumers with different layouts. Compare the
    transferred result with separate execution of each producer, down
    to the cell identity and the history of payload retirement. -/
open Makoto.S1 Schema Raw Full SharedHeap HostReserve.Shared.Consume
open Makoto.S1.HostReserve.Shared.Export (make)
namespace ConsumeProbe
set_option autoImplicit false
set_option maxRecDepth 8192

private def failCase {α : Type} (msg : String) : IO α := throw (IO.userError msg)
private def span : Schema.Span := ⟨0,0,0⟩
private def iface : Interface := ⟨.Box (.Int .I64),"Box<i64>"⟩
private def handle : Schema.Ty := .Shared iface.ty
private def opt : Schema.Ty := .Option handle
private def releaseAt (d : Nat) : StmtKind := .Drop ⟨d,[]⟩
private def cloneAt (d j : Nat) : StmtKind := .Call (some d) (.Fn 1) [.Shared ⟨j,[]⟩] []

private def localFn (name : String) (extra : List Schema.Ty) (ret : Schema.Ty)
    (code : List StmtKind) : Func :=
  let types := [iface.ty,iface.ty,iface.ty] ++ extra
  let locals := types.zipIdx.map fun x => LocalDecl.mk (.Temp x.2) x.1 false false span
  ⟨⟨"consume",name⟩,true,false,false,false,[],
    [⟨0,.Value⟩,⟨1,.Value⟩,⟨2,.Value⟩],ret,locals,[],[],none,[],[.Alloc],
    some (code.zipIdx.map fun x => Stmt.mk x.1 x.2 span),none,false,span⟩

private def producerFn (short : Bool) (edit : Nat) : Func :=
  let head := [make 3 0 2,make 4 0 (if edit == 18 then 2 else 0)]
  let code := if short then head ++ [releaseAt 3,make 3 0 1,releaseAt 4] else
    head ++ [make 5 0 1,releaseAt 4,releaseAt 5]
  let code := code ++ [.Return (some (.Move (if edit == 19 then 4 else 3)))]
  let f := localFn (if short then "reuse" else "keep") [opt,opt,opt] opt code
  match edit with
  | 20 => {f with effects := [.Alloc,.Io]}
  | 21 => {f with requires := [⟨⟨.Bool false,.Bool,span⟩,.Inline,span⟩]}
  | 22 => {f with ret := .Unit}
  | _ => f

private def actions (edit : Nat) : List StmtKind :=
  let code : List StmtKind := [cloneAt 5 3,cloneAt 6 3,releaseAt 5,.Let 5 (.Use (.Move 3)),
    releaseAt 6,releaseAt 5]
  match edit with
  | 10 => code.dropLast
  | 11 => code.set 1 (cloneAt 5 3)
  | 12 => code.set 4 (releaseAt 3)
  | 13 => code.set 0 (cloneAt 5 4)
  | 14 => code ++ [releaseAt 5]
  | _ => code

private def consumerFn (short : Bool) (edit : Nat) : Func :=
  let args := (List.range 3).map fun j => Schema.Arg.Value (.Move j)
  let args := match edit with
    | 1 => args.set 0 (.Value (.Copy 0))
    | 2 => args.set 1 (.Value (.Move 0))
    | 3 => args.reverse
    | 4 => args.tail
    | _ => args
  let dst := if short then 3 else 4
  let root := if short then 6 else 3
  let arm := if short then [releaseAt 6] else actions edit
  let arm := arm.zipIdx.map fun x => Stmt.mk x.1 (x.2+3) span
  let emptyArm := if edit == 9 then [Stmt.mk (releaseAt dst) 11 span] else []
  let op := StmtKind.Switch (.Move (if edit == 7 then 5 else dst))
    [⟨.Bind 1 [some (if edit == 8 then dst else root)],arm⟩,⟨.None,emptyArm⟩]
  let target := if short then 3 else if edit == 5 then 4 else if edit == 6 then 0 else 2
  let code := [StmtKind.Call (some dst) (.Fn target) args [],op,.Return none]
  let kinds := if short then [opt,handle,handle,handle] else [handle,opt,handle,handle]
  let f := localFn (if short then "discard" else "share") kinds .Unit code
  match edit with
  | 15 => {f with effects := []}
  | 16 => {f with params := f.params.modify 0 (fun z => {z with mode := .Ref})}
  | 17 => {f with locals := f.locals.modify 4 (fun z => {z with ty := handle})}
  | _ => f

private def program (ops : List Func) (edit : Nat) : Schema.Program :=
  let ops := if edit == 23 then ops.modify 0 (fun g => {g with ensures := []}) else ops
  let ops := if edit == 24 then ops.modify 1 (fun g => {g with ensures := []}) else ops
  let more := if edit == 25 then [{consumerFn true 0 with body := none}] else []
  ⟨"consume",["src/main.mkt"],[],[],[],[],ops ++ [producerFn false edit,producerFn true 0,
    consumerFn false edit,consumerFn true 0] ++ more,[],none⟩

private def bytes (p : Schema.Program) : IO (List UInt8) := do
  let some (n,w) := Windows.CoreBytes.encode 512 (Schema.encode p) | failCase "encoding"
  return (List.range n).map fun j => (w >>> (8*j)).toUInt8

private def oracle (mask i : Nat) := ((mask >>> (i-41)) % 2) == 1
private def prior (mask n : Nat) := ((List.range n).filter fun k => oracle mask (41+k)).length

private def payload := [boxed 57 (number (-(2^63 : Int)) .I64),boxed 17 (number 5 .I64),
  boxed 101 (number 33 .I64)]
private def request (fid steps depth fuel : Nat) : HostReserve.VC.Input :=
  ⟨fid,payload,⟨steps,depth⟩,fuel,41,Effects.World.finite [],Calls.noInput⟩

private def history (short grant : Bool) : List (Bool × List Nat) :=
  let old := if short then [[],[3],[4,3],[4],[3,4],[3]] else [[],[3],[4,3],[5,4,3],[5,3],[3]]
  let active := if !grant then [[]] else if short then [[6],[]] else
    [[3],[5,3],[6,5,3],[6,3],[5,6],[5],[]]
  (old.map fun xs => (true,xs)) ++
    (([if short then 3 else 4]::active ++ [[],[]]).map fun xs => (false,xs))

private def exercise (bs : List UInt8) (p : Schema.Program) (short : Bool) : IO Unit := do
  let fid := if short then 5 else 4
  let some f := p.fns[fid]? | failCase "missing caller"
  let some task := check p iface f | failCase "caller check"
  let draw := if short then 2 else 0
  let some expected := payload[if short then 1 else 2]? | failCase "payload"
  unless task.output.draw == draw && task.caller.callee == fid-2 && task.count == 3 do
    failCase "producer selection"
  for mask in List.range 8 do
    let o := oracle mask
    let grant := o (41+draw)
    let want := history short grant
    let cost := want.length-1
    unless cost == ticks task o 41 do failCase "wrong tick charge"
    let q := request fid cost 2 (cost+1)
    let .success out := entry bs iface q o | failCase s!"entry {fid} {mask}"
    let .success child := HostReserve.Shared.Export.enter p iface {q with fid := fid-2} o
      | failCase "producer alone"
    let actual := out.history.map fun s => (s.child.isSome,s.mem.roots)
    unless actual == want && out.value == Full.unit && out.state.ticks == cost &&
        out.state.live.fid == fid && out.state.saved.isEmpty do failCase s!"history {fid} {mask}"
    let some receipt := out.history[6]? | failCase "handoff"
    let [.pending dst c] := receipt.mem.cells | failCase "pending option"
    unless dst == task.caller.dst && c.isSome == grant &&
        c.map Cell.id == child.value.map Cell.id && c.map Cell.value == child.value.map Cell.value &&
        receipt.mem.data.store.retired == child.memory.data.store.retired &&
        receipt.mem.data.stock == child.memory.data.stock do failCase "wrong handoff"
    if let some cell := c then
      unless cell.id == 102 + prior mask draw && cell.value == expected do failCase "draw or source"
    let final := out.memory.mem
    let grants := prior mask 3
    unless final.data.stock == List.range' (102+grants) (q.fuel-grants) &&
        final.data.store.retired == HostReserve.Shared.Export.owners c ++
        child.memory.data.store.retired && final.data.next == 44 && final.cells.isEmpty &&
        final.data.store.ids.isEmpty do failCase "final ownership"
    for s in out.history do
      unless s.mem.books.mergeSort == [17,57,101] ++ List.range' 102 q.fuel do
        failCase "lost or duplicated name"
      if s.child.isNone then
        unless s.mem.data.next == 44 && s.mem.data.stock == final.data.stock &&
            s.mem.data.store.ids.isEmpty do failCase "caller charged another allocation"
    for cut in [request fid cost 1 (cost+1),request fid (cost-1) 2 (cost+1),
        request fid cost 2 cost] do
      let .rejected .limit .. := enter p iface cut o | failCase "resource limit"

end ConsumeProbe
open ConsumeProbe

def main : IO Unit := do
  let some ops := [.SharedTryNew,.SharedClone].mapM (Heap.Contracts.record iface.ty iface.spelling)
    | failCase "records"
  let bs ← bytes (program ops 0)
  let some p := verify bs iface | failCase "positive"
  for short in [false,true] do exercise bs p short
  for edit in List.range' 1 25 do
    let changed ← bytes (program ops edit)
    unless (decodeAll changed).isSome do failCase s!"undecodable edit {edit}"
    if (verify changed iface).isSome then failCase s!"accepted edit {edit}"
  if (verify bs {iface with spelling := "Box<u64>"}).isSome ||
      (verify bs.dropLast iface).isSome || (verify (bs ++ [0]) iface).isSome then
    failCase "spelling or byte edit"
  let q := request 4 15 2 16
  for args in [payload.set 1 (boxed 57 (number 1 .I64)),payload.set 0 (number 7 .I64),
      payload.tail] do
    let .rejected .invalid .. := entry bs iface {q with args} (oracle 7) | failCase "bad inputs"
  IO.println "Two decoded Shared producer and consumer pairs, 16 handoffs and 48 resource limits."
  IO.println "All handoffs match stand-alone production and conserve names at every step."
  IO.println "25 decoded edits, one interface edit, two byte edits and three invalid inputs rejected."
