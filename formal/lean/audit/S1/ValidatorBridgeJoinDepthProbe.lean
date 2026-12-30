import ValidatorBridgeJoinNestedCases
import ValidatorBridgeJoinOuter

/-! Emit each entry and every exit after validating the complete statement tree.
    The site and depth identify each position independently of the
    projected state. -/
open Makoto.S1 Schema Raw Raw.Full HostLive ValidatorBridge.Flow Joins.Interprocedural
open Lean (Json toJson)
set_option autoImplicit false

private def projection : Schema.Proj → Json
  | .Index i => Json.mkObj [("Index",toJson i)]
  | .Range l r => Json.mkObj [("Range",toJson [l,r])]
  | .Variant i => Json.mkObj [("Variant",toJson i)]
  | .Field i => Json.mkObj [("Field",toJson i)]
  | .Deref => toJson "Deref"

private def pairs {α : Type} [Lean.ToJson α] (xs : List (Schema.Place × α)) := toJson (xs.map fun (p,z) =>
  Json.arr #[Json.mkObj [("local",toJson p.localId),("proj",toJson (p.proj.map projection))],toJson z])


private def fields (x : ValidatorBridge.Flow.Init) : Json :=
  Json.arr #[toJson x.whole,toJson x.maybe,pairs x.holes,pairs x.variants,pairs x.lengths]

private def fail {α : Type} (why : String) : IO α := throw (IO.userError why)


private def controls : IO Unit := do
  let run (edit n : Nat) :=
    let p := Joins.Cases.examplePkg edit
    let f := Joins.Cases.exampleFn edit
    let a := Static.action p f
    Joins.Nested.review p f a a n (Joins.Cases.code edit)
  let some (_,rows) := run 0 32 | fail "missing loop"
  unless rows.map Prod.fst == [(0,0),(3,4),(3,5),(2,3),(1,2),(2,7),(2,8),(1,6),(0,1),(0,9)] do
    fail "wrong nested traversal"
  if (run 0 1).isSome then fail "accepted exhausted traversal"
  for edit in [1,2,3,4,5] do
    if (run edit 32).isSome then fail s!"accepted changed loop {edit}"
  -- Only one branch writes the local. Clearing that branch's whole
  -- bit leaves the merged state unchanged.
  let f := Entry.Cases.fn 1 0 2
  let p := Entry.Cases.pkg f
  let some (x::xs) := f.body | fail "missing branch"
  let a := Static.action p f
  -- Isolate the ghost guard with a synthetic transfer. The unfiltered
  -- report succeeds at either depth. Only the outer binding survives
  -- projection to the two older reports.
  let g := Entry.Cases.stmt 1 (.Ghost (.Let 1 Joins.Cases.rank))
  let inner := Entry.Cases.stmt 0 (.If (.Copy 0) [g] []) :: xs
  let act : Joins.Action := fun k s =>
    match k with | .Ghost _ => some ⟨some s,[]⟩ | _ => a k s
  unless (Joins.Nested.review p f act act 32 (g::xs)).isSome &&
      (Joins.Nested.report p f act act 32 inner).isSome &&
      (Joins.Nested.review p f act act 32 inner).isNone do fail "missed a nested ghost binding"
  let b : Joins.Action := fun k s =>
    (a k s).map fun out => match k with
      | .Let 1 _ => {out with next := out.next.map fun u => {u with whole := u.whole.set 1 false}}
      | _ => out
  let arm (act : Joins.Action) := Joins.scanWith (Joins.Nested.route p f act) 32 [x] (Static.begin f)
  let some left := arm a | fail "missing initial arm"
  let some right := arm b | fail "missing altered arm"
  unless left.next.isSome && decide (left.next = right.next ∧ left.exits = right.exits) do
    fail "mutation affected the parent"
  unless (Joins.Nested.review p f a a 32 (x::xs)).isSome &&
      (Joins.Nested.review p f b b 32 (x::xs)).isSome &&
      (Joins.Nested.review p f a b 32 (x::xs)).isNone do
    fail "missed the changed nested state"

def main (paths : List String) : IO Unit := do
  controls
  for path in paths do
    let some name := (System.FilePath.mk path).fileStem | fail "missing name"
    let bs := (← IO.FS.readBinFile path).data.toList
    let some p := Goal.Subset.readCore bs | fail s!"invalid input {path}"
    unless p.package == name do fail "wrong package"
    let ids := bodies p
    let echo := name == "echo"
    let ordinary := Ordinary.all p 256
    let slots := if echo then Service.slots else ids
    let scope := if ordinary then Scope.ordinary else Scope.host slots
    let route := if ordinary then Route.ordinary Ordinary.rule else Route.host slots.contains
    unless checked p 256 scope && entries p scope == slots do fail "unchecked calls"
    if echo then
      unless (Service.check p 256).isSome && ids.filter (fun i => !slots.contains i) == [7,10,14] do
        fail "unsupported service"
    for i in ids do
      let some f := p.fns[i]? | fail "missing slot"
      let some code := f.body | fail "missing body"
      let (raw,marked) := if slots.contains i then
          (route.action p f,Joins.Nested.marked p f route)
        else
          (Service.externals p f false,Service.externals p f true)
      if slots.contains i && !Calls.declared p f then fail "missing declaration"
      let some (entryState,events) := Joins.Nested.review p f raw marked 256 code |
        fail s!"unmatched walk {name} {i}"
      let outer := events.filter fun e => e.1.1 == 0
      unless outer.map (·.1.2) == code.map (·.site) do fail "missing outer statement"
      IO.println (Json.arr #[toJson name,toJson i,toJson 0,Json.null,fields entryState]).compress
      for ((depth,site),post) in events do
        IO.println (Json.arr #[toJson name,toJson i,toJson depth,toJson site,toJson (post.map fields)]).compress
    (← IO.getStdout).flush
