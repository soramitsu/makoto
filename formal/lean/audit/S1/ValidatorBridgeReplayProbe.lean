import ValidatorBridgeReplaySource

/-! Feed the combined initialization report to the source checker. The
    driver separates package and slot ranges. The checker recomputes
    every accepted byte and never reads the candidate to select a rule. -/
open Makoto.S1 Raw Raw.Full ValidatorBridge.Flow.Joins Interprocedural
set_option autoImplicit false

private def fail {α : Type} (why : String) : IO α := throw (IO.userError why)

private def bytes (xs : List String) := (String.join xs).toUTF8.data

private def atSlot (name : String) (i : Nat) (line : String) : Bool :=
  line.startsWith s!"[\"{name}\",{i},"

private def change (s before after : String) : IO String := do
  let first::rest := s.splitOn before | fail "empty split"
  if rest.isEmpty then fail s!"missing test input {before}"
  return first ++ after ++ String.intercalate before rest

private def sourceControls (bs : List UInt8) (rows : List String) : IO Unit := do
  let some original := String.fromUTF8? ⟨bs.toArray⟩ | fail "source encoding"
  let candidate := bytes rows
  let check (input : List UInt8) (claim : Array UInt8) := Replay.replay input 256 .ordinary true claim
  -- A different constant can have the same initialization report.
  -- Each source is rechecked independently.
  let other ← change original "61680" "61681"
  unless (check other.toUTF8.data.toList candidate).isSome do fail "rejected compatible source"
  -- The first call now reads its own uninitialized result. Its local
  -- has the same type, and we supply the original, unaltered report.
  let bad ← change original "\"Copy\":0" "\"Copy\":1"
  let badBytes := bad.toUTF8.data.toList
  let some program := Goal.Subset.readCore badBytes | fail "source control did not decode"
  unless (Replay.examine program 256 .ordinary 5).isNone &&
      (check badBytes candidate).isNone do fail "accepted uninitialized argument"
  if (check (bs ++ [32]) candidate).isSome || (Replay.replay bs 0 .ordinary true candidate).isSome then
    fail "accepted malformed source or expired walk"
  let first::second::rest := rows | fail "missing observations"
  let flag ← change first "false" "true"
  let some inner := rows.find? (·.startsWith "[\"mask\",5,1,") | fail "missing inner exit"
  let altered ← change inner "true" "false"
  for edit in [flag::second::rest,second::first::rest,first::rows,rows.dropLast,
      rows.map (fun r => if r == inner then altered else r)] do
    if (check bs (bytes edit)).isSome then fail "accepted changed report"

private def closureControls (bs : List UInt8) (ids : List Nat) (rows : List String) : IO Unit := do
  let without (i : Nat) := bytes (rows.filter fun line => !(atSlot "gate" i line))
  let check (slots : List Nat) := Replay.replay bs 256 (.host slots)
  unless (check (ids.erase 7) false (without 7)).isSome do fail "closed subset refused"
  if (check (ids.erase 7) true (without 7)).isSome then fail "subset accepted as whole"
  if (check (ids.erase 5) false (without 5)).isSome then fail "missing required host callee"
  if (check [] false #[]).isSome || (check (ids ++ ids) false (bytes (rows ++ rows))).isSome then
    fail "empty or repeated slots"

def main (args : List String) : IO Unit := do
  let report::paths := args | fail "expected ordered observations and Core files"
  let data ← IO.FS.readBinFile report
  let some text := String.fromUTF8? data | fail "report encoding"
  let lines := (text.splitOn "\n").dropLast.map (· ++ "\n")
  unless bytes lines == data.data do fail "unframed report"
  let mut rest := lines
  let mut count := 0
  let mut whole := 0
  let mut accepted := 0
  for path in paths do
    let some name := (System.FilePath.mk path).fileStem | fail "missing name"
    let bs := (← IO.FS.readBinFile path).data.toList
    let some p := Goal.Subset.readCore bs | fail s!"invalid source {path}"
    unless p.package == name do fail "wrong package"
    let all := rest.takeWhile (·.startsWith s!"[\"{name}\",")
    rest := rest.drop all.length
    let echo := name == "echo"
    let host := ["gate","files","echo","crypto","tls"].contains name
    let ids := if echo then Service.slots else bodies p
    let scope := if host then Scope.host ids else Scope.ordinary
    let rows := if echo then all.filter (fun line => ![7,10,14].any (fun i => atSlot name i line)) else all
    let some (q,frames) := Replay.replay bs 256 scope (!echo) (bytes rows) |
      fail s!"rejected report {name}"
    unless q.package == name && frames.map Replay.Frame.slot == ids do fail "changed selection"
    if echo then
      unless (bodies q).filter (fun i => !ids.contains i) == [7,10,14] do fail "changed Echo selection"
      if (Replay.replay bs 256 scope true (bytes rows)).isSome ||
          (Replay.replay bs 256 (.host (bodies p)) true (bytes all)).isSome then
        fail "accepted whole Echo"
    else whole := whole + 1
    if name == "mask" then sourceControls bs rows
    if name == "gate" then closureControls bs ids rows
    IO.println s!"{name} accepted {frames.length}/{(bodies q).length} bodies, {rows.length} observations"
    (← IO.getStdout).flush
    accepted := accepted + frames.length
    count := count + rows.length
  unless rest.isEmpty do fail "unconsumed observations"
  IO.println s!"Replayed {count} observations for {accepted} bodies, {whole}/{paths.length} whole packages."
