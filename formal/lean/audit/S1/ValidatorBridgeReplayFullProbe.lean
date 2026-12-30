import ValidatorBridgeReplayFull

/-! Give the checker unfiltered package reports. The expected
    classification is a regression check after selection. -/
open Makoto.S1 Raw Raw.Full ValidatorBridge.Flow.Joins Interprocedural Replay
set_option autoImplicit false

private def fail {α : Type} (why : String) : IO α := throw (IO.userError why)

private def cascade (p : Schema.Program) (broken : Nat) (one two final : List Nat) : IO Unit := do
  let some f := p.fns[broken]? | fail "missing leaf"
  let q := {p with fns := p.fns.set broken {f with body := some []}}
  let first := Maximum.prune q 256 (bodies q)
  let second := Maximum.prune q 256 first
  unless first == one && second == two && Automatic.kept q 256 == final &&
      Maximum.prune q 256 final == final do fail "lost transitive rejection"

private def silent : Automatic.Extra := fun _ _ _ _ _ => none

private def gateControls (p : Schema.Program) (xs : List Replay.Frame) (bs : List UInt8) : IO Unit := do
  let checked (fs : List Replay.Frame) := Automatic.check silent bs 256 (render p fs)
  let shortened := xs.filter (fun x => x.slot != 7)
  unless (replay bs 256 (.host [5,6,8]) false (render p shortened)).isSome do
    fail "the smaller closed selection should replay"
  if (checked shortened).isSome || (checked xs.reverse).isSome ||
      (checked (xs ++ xs)).isSome then fail "accepted a noncanonical selection"
  unless (checked xs).isSome do fail "supplement affected a closed selection"
  if (Automatic.check silent bs 0 (render p xs)).isSome then fail "accepted empty selection"

private def residual (p : Schema.Program) (xs only : List Replay.Frame) (bs : List UInt8) : IO Unit := do
  let some f := xs.find? (fun x => x.slot == 7) | fail "missing residual body"
  let some i := f.exits.findIdx? (fun e => e.1.1 > 0) | fail "missing nested residual row"
  let some e := f.exits[i]? | fail "missing exit"
  let edited := {f with exits := f.exits.set i ((e.1.1,e.1.2+1),e.2)}
  let changed := xs.map fun frame => if frame.slot == f.slot then edited else frame
  let check (frames : List Replay.Frame) := Automatic.check Service.externals bs 256 (render p frames)
  if (check only).isSome || (check changed).isSome ||
      (Automatic.check silent bs 256 (render p xs)).isSome then fail "lost residual observation"
  unless (Service.check p 256).isSome do fail "missing independent handle checks"

def main (args : List String) : IO Unit := do
  let report::paths := args | fail "expected ordered observations and Core files"
  let data ← IO.FS.readBinFile report
  let some text := String.fromUTF8? data | fail "report encoding"
  let lines := (text.splitOn "\n").dropLast.map (· ++ "\n")
  unless (String.join lines).toUTF8.data == data.data do fail "unframed report"
  let mut rest := lines
  let mut ordinaryCount := 0
  let mut hostCount := 0
  let mut covered := 0
  let mut total := 0
  let mut bodiesSeen := 0
  for path in paths do
    let some name := (System.FilePath.mk path).fileStem | fail "missing name"
    let bs := (← IO.FS.readBinFile path).data.toList
    let rows := rest.takeWhile (·.startsWith s!"[\"{name}\",")
    rest := rest.drop rows.length
    let claim := (String.join rows).toUTF8.data
    let some (p,xs) := Automatic.check Service.externals bs 256 claim |
      fail s!"rejected report {name}"
    let scope := Automatic.choose p 256
    let ids := entries p scope
    let missing := (bodies p).filter fun i => !ids.contains i
    let selected := xs.filter fun x => ids.contains x.slot
    let count := (selected.map fun x => x.exits.length + 1).sum
    unless p.package == name && xs.map Replay.Frame.slot == bodies p &&
        selected.map Replay.Frame.slot == ids && !ids.isEmpty do fail "changed frame order"
    unless missing == (if name == "echo" then [7,10,14] else []) do fail "unexpected exclusions"
    match scope with
    | .ordinary => ordinaryCount := ordinaryCount + ids.length
    | .host _ => hostCount := hostCount + ids.length
    if name == "gate" then
      cascade p 8 [5,6,7] [6,7] [7]
      gateControls p xs bs
    if name == "files" then cascade p 5 [6,7] [7] []
    if name == "echo" then residual p xs selected bs
    IO.println s!"{name} selected {ids.length}/{xs.length} bodies and {count}/{rows.length} observations, residual {missing}"
    (← IO.getStdout).flush
    covered := covered + count
    total := total + rows.length
    bodiesSeen := bodiesSeen + xs.length
  unless rest.isEmpty && ordinaryCount == 42 && hostCount == 29 &&
      covered == 1235 && bodiesSeen == 74 && total == 1377 do fail "changed complete replay"
  IO.println s!"Replayed all {total} observations for {bodiesSeen} bodies. Safety covers {ordinaryCount} ordinary and {hostCount} host bodies."
