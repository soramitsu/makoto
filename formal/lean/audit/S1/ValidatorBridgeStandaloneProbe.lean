import ValidatorBridgeStandaloneReuse

/-! Validate the original programs without a report or a host verdict.
    Test source edits independently from malformed encodings and rejected
    runtime arguments. -/
open Makoto.S1 Raw Full ValidatorBridge.Flow.Joins
open ValidatorBridge.Flow.Joins.Standalone
set_option autoImplicit false

private def failed {α : Type} (why : String) : IO α := throw (IO.userError why)

private def changed (bytes : ByteArray) (before after : String) : IO (List UInt8) := do
  let some text := String.fromUTF8? bytes | failed "invalid source encoding"
  let [l,r] := text.splitOn before | failed s!"expected one instance of {before}"
  let wire := (l ++ after ++ r).toUTF8.data.toList
  unless (Goal.Subset.readCore wire).isSome do failed "source edit did not decode"
  return wire

private def pair (a : Audit) : IO Unit := do
  let b : Budget := ⟨32,4⟩
  let root := Value.node .array [number 0 .U8]
  let args := [root,root,number 9 .U8,number 5 .U8]
  let some first := a.beginAt 5 args b | failed "pair arguments"
  for bad in [args.dropLast,args.set 2 (number 9 .I64),args.set 3 (number 256 .U8),
      args.set 0 (Value.node .array [empty]),args.set 1 (boxed 0 (number 0 .U8))] do
    if (a.beginAt 5 bad b).isSome then failed "bad slice or scalar accepted"
  let .success out := drive machine Calls.engine a.program first.fn b 32 first.control
    (Calls.boot first.fn 5 first.store b) | failed "pair run"
  let slots := out.memory.live.store.locals
  unless same out.value (number 4 .U8) && slots[0]? == some (.node .array [number 9 .U8]) &&
      slots[1]? == some (.node .array [number 5 .U8]) do failed "pair writeback"
  let short : Budget := ⟨1,4⟩
  let some x := a.beginAt 5 args short | failed "short preparation"
  let .rejected .limit _ _ := drive machine Calls.engine a.program x.fn short 32 x.control
    (Calls.boot x.fn 5 x.store short) | failed "short budget"

private def ownerInputs (bytes : ByteArray) : IO Unit := do
  let anchor := r#""name":{"module":"main","name":"nothing_to_test_without_the_host"},"params":"#
  let before := r#""locals":[],"# ++ anchor ++ "[]"
  let localDecl (name : String) :=
    r#"{"ghost":false,"mutable":false,"origin":{"Source":{"name":""# ++ name ++
    r#"","shadow":0}},"span":{"file":0,"hi":33,"lo":18},"ty":{"Box":{"Int":"U8"}}}"#
  let after := r#""locals":["# ++ localDecl "left" ++ "," ++ localDecl "right" ++ "]," ++
    anchor ++ r#"[{"local":0,"mode":"RefMut"},{"local":1,"mode":"RefMut"}]"#
  let wire ← changed bytes before after
  let some a := Standalone.inspect wire 256 true | failed "two boxed loans"
  let value (i : Nat) := boxed i (number 42 .U8)
  let b : Budget := ⟨12,2⟩
  unless (a.beginAt 7 [value 3,value 4] b).isSome &&
      (a.beginAt 7 [value 3,value 3] b).isNone do failed "box owner distinction"

private def gate (bytes : ByteArray) : IO Unit := do
  let wire ← changed bytes r#""lhs":{"Copy":0},"op":"Ne""# r#""lhs":{"Copy":99},"op":"Ne""#
  let some a := Standalone.inspect wire 256 false | failed "remaining independent body"
  unless a.ids == [7] && a.omitted == [5,6,8] && (a.beginAt 7 [] ⟨10,1⟩).isSome &&
      (Standalone.inspect wire 256 true).isNone && (Standalone.check wire 256 64).isNone do
    failed "transitive rejection"
  ownerInputs bytes

private def task (bytes : ByteArray) : IO Unit := do
  let target ← changed bytes r#""callee":14,"dst":35"# r#""callee":9999,"dst":35"#
  let some a := Standalone.inspect target 256 false | failed "spawn damaged unrelated bodies"
  unless (a.control 64).isNone && (Standalone.check target 256 64).isNone do
    failed "accepted missing task"
  let callback ← changed bytes r#""callee":13,"dst":null,"mutex""# r#""callee":9999,"dst":null,"mutex""#
  let some l := Standalone.inspect callback 256 false | failed "lock damaged unrelated bodies"
  unless (l.control 64).isNone && (Standalone.check callback 256 64).isNone do
    failed "accepted missing lock callback"
  let move ← changed bytes r#""Move":2}},{"Value":{"Copy":3}}],"callee":{"Fn":7}"#
    r#""Move":1}},{"Value":{"Copy":3}}],"callee":{"Fn":7}"#
  let some m := Standalone.inspect move 256 false | failed "lost independent bodies"
  unless m.omitted == [7,10,14] && (m.control 64).isSome &&
      (Standalone.check move 256 64).isNone do failed "accepted repeated capture"

def main (args : List String) : IO Unit := do
  let dir :: flags := args | failed "expected Windows Core directory"
  let fast := flags == ["--scan"]
  unless fast || flags.isEmpty do failed "unexpected options"
  let mut ordinary := 0
  let mut host := 0
  let mut total := 0
  for name in ["codec","crypto","divrem","echo","files","fill","gate","ledger","mask",
      "octet","pair","search","tls","transfer","workspace"] do
    let bytes ← IO.FS.readBinFile (dir ++ "/" ++ name ++ ".json")
    let bs := bytes.data.toList
    let direct := name != "echo"
    let some fid := (Goal.Subset.readCore bs).bind Schema.Program.entry | failed "entry"
    let ids := if direct then [] else [10]
    let some a := Standalone.scan bs 256 64 ids fid | failed s!"scan failed {name}"
    if !fast || direct then
      let some (v,i) := Standalone.check bs 256 64 | failed s!"entry failed {name}"
      unless i == fid && v.ids == a.ids do failed "different scan"
    if !direct && (Standalone.scan bs 256 64 [] fid).isSome then failed "missing task"
    let count := (Interprocedural.bodies a.program).length
    unless a.program.package == name && a.program.entry == some fid && (a.control 0).isNone &&
        a.ids.length + a.omitted.length == count &&
        a.omitted == (if direct then [] else [7,10,14]) &&
        (Standalone.inspect bs 256 true).isSome == direct &&
        (a.beginAt fid [] ⟨10,1⟩).isSome == direct &&
        (a.beginAt fid [] ⟨10,0⟩).isNone && (a.beginAt fid [unit] ⟨10,1⟩).isNone do
      failed s!"entry coverage {name}"
    for i in a.omitted do
      if (a.beginAt i [] ⟨10,1⟩).isSome then failed "exposed an omitted function"
    match a.scope with
    | .ordinary => ordinary := ordinary + a.ids.length
    | .host _ => host := host + a.ids.length
    total := total + count
    IO.println s!"{name} entry {fid}, checked bodies {a.ids.length}/{count}, omitted {a.omitted}"
    (← IO.getStdout).flush
    if name == "echo" then task bytes
    if name == "pair" then pair a
    if name == "gate" then
      if (Standalone.inspect bs 0 false).isSome || (Standalone.inspect bs.dropLast 256 false).isSome ||
          (Standalone.inspect (bs ++ [10]) 256 false).isSome then failed "scan or framing"
      gate bytes
  unless ordinary == 42 && host == 29 && total == 74 do failed "coverage changed"
  IO.println "15 entries, 42 ordinary and 29 host bodies."
  if fast then IO.println "Echo launch requires the same verified Core and task table."
  else IO.println "Echo launch passed independent verification from Core."
