import DataCallRun
import HostReadyInputs

/-! Check the original print_bytes sites on synthetic typed stores.
    Compare the event with the independent shared argument reader.
    The calls machine observes the event and projects away stdout. -/
open Makoto.S1 Schema Raw Full HostLive
open HostLive.Samples (program failCase gather)
set_option autoImplicit false

private def malformed (g : Func) : IO (List Func) := do
  let [d] := g.locals | failCase "unexpected local count"
  return [{g with intrinsic := some .EprintBytes},{g with effects := []},
    {g with name := ⟨"@builtin","print_str"⟩},{g with body := some []},
    {g with span := ⟨0,0,0⟩},{g with inlineAlways := true},{g with clearRegisters := true},
    {g with params := [⟨0,.Value⟩]},{g with params := [⟨1,.Ref⟩]},
    {g with locals := [{d with ghost := true}]},{g with locals := [{d with isMutable := true}]},
    {g with locals := [{d with span := ⟨0,0,0⟩}]},{g with locals := [{d with origin := .Temp 0}]},
    {g with locals := [{d with origin := .Source "x" 1}]},
    {g with locals := [{d with ty := .Slice (.Int .U16)}]},{g with ret := .Bool}]

private def check (path pkg : String) (expected : List (Nat × Nat)) : IO Nat := do
  let p ← program path
  unless p.package == pkg do failCase s!"expected {pkg}"
  let mut seen := []
  let mut rejected := 0
  for (f,fid) in p.fns.zipIdx do
    let some body := f.body | continue
    for stmt in gather body do
      let .Call dst (.Fn i) args ghosts := stmt.kind | continue
      let some g := p.fns[i]? | failCase "missing callee"
      let some .PrintBytes := g.intrinsic | continue
      let [.Shared q] := args | failCase "changed call shape"
      let some (.bytes target) := Calls.printSite p dst i args ghosts | failCase "not a byte site"
      let s := Trial.initial f f.locals.length args
      unless decide (q = target) && Full.typed p f s do failCase "wrong place or untyped store"
      let some (.shared bs) := readArg p f s (.Shared q) | failCase "shared input"
      let some (.inl event) := Calls.Output.event s (.bytes target) | failCase "missing byte event"
      unless event == bs.map Fin.val && !event.isEmpty do failCase "changed byte content"
      let m := Calls.boot f fid s ⟨1,1⟩
      let .ok done := Calls.perform p m stmt.kind | failCase "failed console dispatch"
      unless done.data.live.store.locals == s.locals && done.data.live.store.tickets == s.tickets &&
          done.data.live.store.retired == s.retired && done.result.isNone do failCase "store changed"
      for broken in ← malformed g do
        if (Calls.output broken dst args ghosts).isSome then failCase "declaration mutation"
        rejected := rejected + 1
      if (Calls.output g (some 0) args ghosts).isSome ||
          (Calls.output g none [.Mut q] ghosts).isSome ||
          (Calls.output g none [] ghosts).isSome then failCase "call shape mutation"
      rejected := rejected + 3
      let some root := s.locals[q.localId]? | failCase "missing array"
      let mut j := 0
      if let [.Range lo _] := q.proj then
        let some a := s.nat lo | failCase "missing low index"
        j := a
        unless s.tickets.length == 2 do failCase "missing tickets"
        for mark in s.tickets do
          let dropped := {s with tickets := s.tickets.erase mark}
          if (Calls.Output.event dropped (.bytes target)).isSome then failCase "missing range ticket"
          rejected := rejected + 1
      for bad in [number (-1) .U8,number 256 .U8,number 0 .Usize,empty] do
        let changed := Full.Value.node .array (root.children.set j bad)
        let broken := {s with locals := s.locals.set q.localId changed}
        if (Calls.Output.event broken (.bytes target)).isSome then failCase "invalid byte"
        let .error .invalid := Calls.perform p {m with live := {m.live with store := broken}} stmt.kind
          | failCase "invalid event executed"
        rejected := rejected + 1
      seen := (fid,stmt.site)::seen
  unless expected.length == seen.length && expected.all seen.contains do failCase "changed print sites"
  return rejected

def main (paths : List String) : IO Unit := do
  let [files,tls,crypto] := paths | failCase "expected files.json, tls.json and crypto.json"
  let a ← check files "files" [(7,7),(7,14)]
  let b ← check tls "tls" [(8,94),(8,109),(9,144),(9,157),(9,169)]
  let c ← check crypto "crypto" [(5,7),(5,16),(6,18)]
  unless a+b+c == 240 do failCase "changed control count"
  IO.println s!"print_bytes 10 events, 5 ranges, {a+b+c} rejected controls"
