import HostHeapRelayTrace
import HostHeapHandoffEntry

/-! Decode a wrapper and nested private recipients. The inner call keeps
    both a parent and a grandparent alias parked. The wrapper then
    reuses its moved slot for the result of a second direct call. -/
open Makoto.S1 Schema Raw Full SharedHeap HostReserve.Shared.Relay
set_option autoImplicit false
set_option maxRecDepth 8192

private def failCase {α : Type} (msg : String) : IO α := throw (IO.userError msg)
private def span : Schema.Span := ⟨0,0,0⟩
private def iface : Interface := ⟨.Box (.Int .I64),"Box<i64>"⟩
private def handle : Schema.Ty := .Shared iface.ty

private def body (name : String) (visible : Bool) (types : List Schema.Ty)
    (ret : Schema.Ty) (code : Block) : Func :=
  let locals := types.zipIdx.map fun x => LocalDecl.mk (.Temp x.2) x.1 false false span
  ⟨⟨"relay",name⟩,visible,false,false,false,[],[⟨0,.Value⟩],ret,locals,[],[],none,[],
    if visible then [.Alloc] else [],some code,none,false,span⟩

private def cloneAt (dst src site : Nat) : Stmt :=
  ⟨.Call (some dst) (.Fn 1) [.Shared ⟨src,[]⟩] [],site,span⟩
private def releaseAt (j site : Nat) : Stmt := ⟨.Drop ⟨j,[]⟩,site,span⟩
private def passAt (d i j site : Nat) : Stmt := ⟨pass d i j,site,span⟩

private def leaf (edit : Nat) : Func :=
  let operand : Schema.Operand := if edit == 2 then .Copy 2 else .Move (if edit == 3 then 0 else 2)
  let code := [cloneAt 1 0 0,⟨.Let 2 (.Use (.Move 1)),1,span⟩] ++
    (if edit == 1 then [] else [releaseAt 0 2]) ++ [⟨.Return (some operand),3,span⟩]
  let f := body "leaf" false [handle,handle,handle] handle code
  if edit == 4 then {f with isPublic := true}
  else if edit == 5 then {f with effects := [.Alloc]}
  else if edit == 6 then {f with ret := .Unit}
  else f

private def middle (edit level : Nat) : Func :=
  let call := passAt (if edit == 7 then 0 else 2) (if edit == 8 then 3 else 2+level)
    (if edit == 9 then 99 else 1) 1
  let code := [cloneAt 1 0 0,call,cloneAt 3 2 2,releaseAt 2 3,releaseAt 0 4,
    ⟨.Return (some (.Move 3)),5,span⟩]
  let f := body s!"middle{level}" false [handle,handle,handle,handle] handle code
  if edit == 10 then {f with params := []}
  else if edit == 11 then {f with test := true}
  else if edit == 12 then {f with requires := [⟨⟨.Bool false,.Bool,span⟩,.Inline,span⟩]}
  else f

private def wrapper (edit levels : Nat) : Func :=
  let arm := [cloneAt 3 2 2,passAt (if edit == 13 then 2 else 4) (2+levels) 3 3,
    passAt 4 (if edit == 14 then 99 else 2) (if edit == 15 then 3 else 4) 4,
    releaseAt 2 5] ++ (if edit == 16 then [] else [releaseAt 4 6])
  let r : HostReserve.Shared.Alias.Body := ⟨0,(0,span),(1,span),(7,span),arm⟩
  body "outer" true [iface.ty,.Option handle,handle,handle,handle] .Unit r.code

private def program (ops : List Func) (edit levels : Nat) : Schema.Program :=
  let ops := if edit == 17 then ops.modify 0 (fun g => {g with ensures := []}) else ops
  let ops := if edit == 18 then ops.modify 1 (fun g => {g with ensures := []}) else ops
  ⟨"relay",["src/main.mkt"],[],[],[],[],ops ++ [leaf edit] ++
    (List.range levels).map (middle edit) ++ [wrapper edit levels],
    [],some (if edit == 19 then 3 else 3+levels)⟩

private def bytes (p : Schema.Program) : IO (List UInt8) := do
  let some (n,w) := Windows.CoreBytes.encode 512 (Schema.encode p) | failCase "encoding"
  return (List.range n).map fun j => (w >>> (8*j)).toUInt8

private def path (depth : Nat) (saved : List Nat) : Nat → List (Nat × List Nat)
  | 0 =>
    let upper := saved.map (3+·)
    [[0],[1,0],[2,0],[2]].map fun xs => (depth,xs ++ upper)
  | n+1 =>
    let upper := saved.map (4+·)
    ([(depth,[0] ++ upper),(depth,[1,0] ++ upper)] ++ path (depth+1) (0::upper) n) ++
      ([[2,0],[3,2,0],[3,0],[3]].map fun xs => (depth,xs ++ upper))

private def expected (levels : Nat) (grant : Bool) : List (Nat × List Nat) :=
  if grant then
    [(0,[1]),(0,[2]),(0,[3,2])] ++ path 1 [2] levels ++ [(0,[4,2])] ++ path 1 [2] 0 ++
      [(0,[4,2]),(0,[4]),(0,[]),(0,[]),(0,[])]
  else [(0,[1]),(0,[]),(0,[]),(0,[])]

private def exercise (ops : List Func) (levels : Nat) : IO Unit := do
  let fid := 3+levels
  let bs ← bytes (program ops 0 levels)
  let some (p,f,_,count,h) := verify bs iface fid 24 | failCase s!"header {levels}"
  unless count == 13+6*levels && h == levels+1 do failCase "time or depth"
  if (HostReserve.Shared.Handoff.check p f iface).isSome ||
      (verify bs iface fid 2).isSome || (verify bs iface 2 24).isSome then
    failCase "entry, structural bound or existing rule"
  let x := boxed 57 (number (-(2^63 : Int)) .I64)
  for grant in [false,true] do
    let wanted := expected levels grant
    let required := wanted.length-1
    unless required == ticks count grant && wanted.length == frames count grant do failCase "charge"
    let o : Heap.Oracle := fun i => if i == 41 then grant else !grant
    for depth in [0,h,h+1,h+3] do
      for steps in [0,required-1,required,required+4] do
        for fuel in [0,required,required+1,required+4] do
          let q : HostReserve.VC.Input :=
            ⟨fid,[x],⟨steps,depth⟩,fuel,41,Effects.World.finite [],Calls.noInput⟩
          let enough := depth > h && steps ≥ required && fuel > required
          match enter p iface 24 q o with
          | .rejected .limit .. => if enough then failCase "unexpected cutoff"
          | .rejected .. => failCase "invalid nested handoff"
          | .success out =>
            let fresh := List.range' 58 fuel
            let paid := if grant then [58,57] else [57]
            let actual := out.history.map fun s => (s.chain.length,s.mem.roots)
            unless enough && out.state.ticks == required && actual == wanted &&
                out.state.saved.isEmpty && out.state.live.fid == fid &&
                out.value == Full.unit && out.memory.chain.isEmpty &&
                out.memory.mem.cells.isEmpty && out.memory.mem.data.store.retired == paid do
              failCase s!"execution {fid} {grant} {steps} {fuel}"
            for s in out.history do
              let t := s.mem
              let active := grant && !t.roots.isEmpty
              unless t.data.next == 42 && t.data.store.ids.isEmpty &&
                  t.data.stock == (if grant then fresh.tail else fresh) &&
                  t.data.store.retired == (if active then [] else paid) &&
                  t.cells.flatMap Entry.ids == (if active then paid else []) &&
                  t.books.mergeSort == 57::fresh do
                failCase s!"lifetime {fid} {grant} {steps} {fuel}"

def main : IO Unit := do
  let some ops := [.SharedTryNew,.SharedClone].mapM (Heap.Contracts.record iface.ty iface.spelling)
    | failCase "records"
  for levels in [0,1,3,6] do exercise ops levels
  for edit in List.range' 1 19 do
    let changed ← bytes (program ops edit 1)
    unless (decodeAll changed).isSome do failCase s!"undecodable control {edit}"
    if (verify changed iface 4 24).isSome then failCase s!"accepted edit {edit}"
  let bs ← bytes (program ops 0 1)
  if (verify bs {iface with spelling := "Box<u64>"} 4 24).isSome ||
      (verify bs.dropLast iface 4 24).isSome || (verify (bs ++ [0]) iface 4 24).isSome then
    failCase "spelling or byte edit"
  IO.println "Four decoded Shared callers, 2 to 8 frames, 64 returns and 448 resource limits."
  IO.println "Nineteen decoded edits, one interface edit and two byte edits rejected."
