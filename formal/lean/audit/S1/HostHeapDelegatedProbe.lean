import HostHeapDelegatedPackage
open Makoto.S1 Schema Raw Full SharedHeap HostReserve.Shared.Delegated
set_option autoImplicit false
set_option maxRecDepth 8192

private def failCase {α : Type} (s : String) : IO α := throw (IO.userError s)
private def iface : Interface := ⟨.Option (.Box (.Int .I64)),"Option<Box<i64>>"⟩

private def obs : HostBox.Obs := fun _ _ => []
private def checkReturn (q : HostReserve.VC.Input) (x : Full.Value) (grant : Bool)
    (state : SharedHeap.State) (value : Full.Value) : IO Unit := do
  let id := x.owners.foldr Nat.max 0 + 1
  let fresh := List.range' id q.fuel
  unless value == Full.unit && state.cells.isEmpty && state.data.next == 42 &&
      state.data.stock == (if grant then fresh.tail else fresh) &&
      state.data.store.retired == (if grant then id::x.owners else x.owners) do
    failCase s!"retirement {q.fid} {grant}"

def main (paths : List String) : IO Unit := do
  let [file] := paths | failCase "expected delegated Core"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := verify [iface] bs 3 | failCase "package"
  let ids := (List.range p.fns.length).filter fun i => (p.fns[i]?).any (·.body.isSome)
  let active := ids.filter fun i => (p.fns[i]?).any (exposed p i)
  let own := ids.filter fun i => (p.fns[i]?).any (standalone [iface] p 3)
  unless p.examples.length == 5 && ids == [5,6,7,8,9,10,11,12,13] &&
      active == [5,6,7,8,9,13] && own == [5,6,7,8,9,11,12,13] &&
      ids.filter (linked [iface] p) == [10] do failCase "coverage"
  if HostReserve.Shared.Alias.accepts [iface] p 3 then failCase "previous boundary"
  for i in [5,6,7,8,9] do
    let some f := p.fns[i]? | failCase "caller"
    for x in [Full.Value.node .none [],.node .some [boxed 57 (number (-9) .I64)]] do
      for grant in [false,true] do
        let o : Heap.Oracle := fun k => if k == 41 then grant else !grant
        let q : HostReserve.VC.Input := ⟨i,[x],⟨40,2⟩,41,41,Effects.World.finite [],Calls.noInput⟩
        if i < 8 then
          let some (a,_,count) := choose [iface] p f | failCase "handoff route"
          let .success out := HostReserve.Shared.Handoff.enter p a q o | failCase "handoff"
          unless out.state.ticks == HostReserve.Shared.Handoff.ticks count grant &&
              (out.history.filter (·.child.isSome)).length ==
                (if grant then (if i == 7 then 15 else 5) else 0) do failCase "child time"
          checkReturn q x grant out.memory.mem out.value
        else if i == 8 then
          let some (a,_) := HostReserve.Shared.Alias.pick [iface] p f | failCase "alias route"
          let .success out := HostReserve.Shared.Alias.enter p a q o | failCase "alias"
          checkReturn q x grant out.memory out.value
        else
          let some a := HostReserve.Shared.lookup [iface] p f | failCase "simple route"
          let .success out := HostReserve.Shared.enter p a q o | failCase "simple"
          checkReturn q x grant out.memory out.value
  for i in [11,12,13] do
    for grant in [false,true] do
      let args := if i == 13 then [] else [number 17 .I64]
      let q : HostBox.Request obs := ⟨i,args,⟨6,2⟩,6,fun _ => grant,41,
        (fun _ a => Host.fallback obs a.call a.initial),Effects.World.finite [],Calls.noInput⟩
      let .success out := HostReserve.enter p q | failCase "ordinary caller"
      unless out.memory.next == (if i == 13 then 41 else 42) &&
          out.value.owners == (if grant && i != 13 then [1] else []) do failCase "ordinary ownership"
  let some g := p.fns[10]? | failCase "recipient"
  let some [clone,move,drop,finish,ret] := g.body | failCase "callee"
  let edits := [{g with isPublic := true},{g with test := true},{g with params := []},
    {g with body := some [clone,move,drop,ret]},
    {g with body := some [clone,move,finish,finish,ret]},
    {g with body := some [clone,move,drop,finish,{ret with kind := .Return (some (.Move 0))}]}]
  for edit in edits do
    if accepts [iface] {p with fns := p.fns.set 10 edit} 3 then failCase "private callee"
  let hidden := {p with fns := p.fns.map fun f => if f.body.isSome then {f with isPublic := false} else f}
  if linked [iface] hidden 10 || accepts [iface] hidden 3 ||
      accepts [iface] {p with entry := some 10} 3 then failCase "visibility"
  let some caller := hidden.fns[5]? | failCase "test caller"
  unless accepts [iface] {hidden with fns := hidden.fns.set 5 {caller with test := true}} 3 do
    failCase "test visibility"
  for i in [5,6,7] do
    let some f := p.fns[i]? | failCase "body"
    let some (_,r,_) := choose [iface] p f | failCase "signature"
    let some alloc := p.fns[r.callee]? | failCase "allocation"
    let arm := r.arm.map fun s => if (HostReserve.Shared.Handoff.user s.kind).isSome then
      {s with kind := HostReserve.Shared.Handoff.pass 10 99} else s
    let bad := {f with body := some ({r with arm := arm} : HostReserve.Shared.Alias.Body).code}
    for edit in [bad,{f with effects := []},{f with ensures := alloc.ensures}] do
      if accepts [iface] {p with fns := p.fns.set i edit} 3 then failCase s!"caller {i}"
  if (verify [] bs 3).isSome || (verify [iface] (bs ++ [0]) 3).isSome then failCase "closure"
  IO.println "Shared package, 8 standalone entries, 1 private recipient, 26 returns and 19 edits rejected"
