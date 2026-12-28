import EchoAtomicBalance

open Makoto.S1 Schema Raw.Full EchoCounter
set_option autoImplicit false
set_option maxRecDepth 8192

private def failCase {α : Type} (s : String) : IO α := throw (IO.userError s)

private def words : IO Unit := do
  for t in [IntTy.U8,.U16,.U32,.U64,.Usize,.U128,.I8,.I16,.I32,.I64,.I128] do
    let span := (2 : Int) ^ Raw.Data.bits t
    let lo := if Raw.Data.signed t then -(span / 2) else 0
    let old := number (lo + span - 1) t
    let one := number 1 t
    let run := fun (operation : Tasks.Atomic V V) => operation.commit AtomicWords.add old
    unless run (.load id) == (old,old) &&
        run (.store one one) == (one,one) && run (.swap one id) == (old,one) &&
        run (.compareExchange old one id) == (old,one) &&
        run (.compareExchange one one id) == (old,old) &&
        run (.fetchAddWrap one id) == (old,number lo t) do failCase "atomic commit"
  IO.println "11 integer types, 66 scheduler outcomes"

private def actions (p : Schema.Program) (f : Site → Stmt) : IO Unit := do
  let m := EchoShared.mutexHandle 9
  let h := EchoShared.counter 10 1
  let some g := p.fns[10]? | failCase "entry"
  let mut hits := 0
  for a in [Site.service,.failed,.poll] do
    let s := refs a m h
    let k := fun i (x : V) => (i,x)
    let some (.atomic 10 1 operation) := request (F := Unit) s 1 (f a) k | failCase "dispatch"
    let atSite := fun t => (EchoCounter.resolve t 1 (f a)).isSome
    if atSite [] || atSite (refs a m m) || atSite (refs a m (EchoShared.counter 0 1)) ||
       atSite (refs a m (EchoShared.counter 10 5)) then failCase "bad counter accepted"
    for n in [0,1,18446744073709551614,18446744073709551615] do
      let ((d,result),out) := operation.commit AtomicWords.add (word n)
      let expected := if a = .poll then n else (n+1)%18446744073709551616
      unless d == dst a && result == word n && out == word expected do failCase "read or write mismatch"
      if a = .poll then
        for y in [0,1,18446744073709551614,18446744073709551615] do
          let frame : Store := {locals := (List.replicate 50 empty).set 22 (word y)}
          let .ok stop := decision g frame n | failCase "load comparison refused"
          unless stop == decide (n ≥ y) do failCase "incorrect exit"
          hits := hits+1
  IO.println s!"12 counter calls, {hits} exit decisions, 12 wrong handles refused"

private def mutations (p : Schema.Program) : IO Unit := do
  let replace := fun i g => {p with fns := p.fns.set i g}
  let mut edits := 0
  for i in [21,22] do
    let some g := p.fns[i]? | failCase "declaration"
    for bad in [{g with intrinsic := none},{g with ret := .Int .I64},{g with ensures := []},
        {g with effects := []},{g with body := some []},{g with params := []}] do
      if EchoCounter.accepts (replace i bad) then failCase "changed declaration"
      edits := edits + 1
  let some child := p.fns[7]? | failCase "worker"
  let some source := child.body | failCase "worker body"
  let some add := source[6]? | failCase "worker call"
  let some entry := p.fns[10]? | failCase "entry"
  let some code := entry.body | failCase "entry body"
  let replaceAt := fun i s => replace 10 {entry with body := some (code.set i s)}
  let some loop := code[21]? | failCase "accept"
  let .While h t inv dec body unroll := loop.kind | failCase "accept loop"
  let some tail := body[16]? | failCase "spawn outcome"
  let .Switch v [ok,err] := tail.kind | failCase "switch"
  let some fallback := err.body[2]? | failCase "failed spawn increment"
  let change := fun bad =>
    let arm := {err with body := err.body.set 2 bad}
    let alt := {tail with kind := .Switch v [ok,arm]}
    replaceAt 21 {loop with kind := .While h t inv dec (body.set 16 alt) unroll}
  let some wait := code[24]? | failCase "wait"
  let .While h' t' inv' dec' more u := wait.kind | failCase "poll loop"
  let some poll := more[0]? | failCase "load"
  let some test := more[1]? | failCase "comparison"
  let alter := fun i st => replaceAt 24 {wait with kind := .While h' t' inv' dec' (more.set i st) u}
  let wrong := {add with kind := .Call (some 35) (.Fn 21) [.Shared ⟨2,[.Deref]⟩,.Value (.Const (.Int "2" .U64))] []}
  for bad in [replace 7 {child with body := some (source.set 6 wrong)},
      replace 7 {child with body := some (source.set 6 fallback)},change add,
      change {fallback with site := 64},alter 0 {poll with kind := .Call (some 46) (.Fn 22) [.Shared ⟨17,[]⟩] []},alter 1 {test with kind := .Let 47 (.Binary .Lt (.Copy 46) (.Copy 22))},
      alter 1 {test with kind := .Let 47 (.Binary .Ge (.Copy 22) (.Copy 46))}] do
    if EchoCounter.accepts bad then failCase "changed call or decision"
    edits := edits + 1
  IO.println s!"{edits} edited declarations and instructions refused"

private def lifecycle : IO Unit := do
  let w : Pending := [reserve 4 5,reserve 4 4,reserve 3 4,reserve 2 3]
  let some a := consume 4 w .service | failCase "last worker"
  let some b := consume 1 a .failed | failCase "parent"
  let some c := consume 2 b .service | failCase "first worker"
  unless w == [some 4,none,some 3,some 2] && c == [some 3] &&
      consume 1 c .poll == some c && consume 3 c .service == some [] do failCase "accounting"
  if (consume 4 a .service).isSome || (consume 1 b .failed).isSome ||
      (consume 3 w .failed).isSome || (consume 2 w .poll).isSome ||
      (consume 5 w .service).isSome || (consume 1 [some 1] .service).isSome then
    failCase "invalid completion"
  IO.println "4 attempts, 6 invalid completions or polls refused"

def main (args : List String) : IO Unit := do
  let [path] := args | failCase "expected Windows Echo Core"
  let bs := (← IO.FS.readBinFile path).data.toList
  unless verify bs && !verify (bs ++ [0]) do failCase "unexpected decoder result"
  let some p := EchoLock.decode bs | failCase "Core"
  let some f := locations p | failCase "sites"
  words
  actions p f
  mutations p
  lifecycle
