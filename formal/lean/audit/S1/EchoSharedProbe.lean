import EchoSharedTask

open Makoto.S1 Schema Raw.Full EchoShared
set_option autoImplicit false
set_option maxRecDepth 8192

private def failCase {α : Type} (s : String) : IO α := throw (IO.userError s)

private def exercise (p : Schema.Program) (stmt : Stmt) (id n : Nat) (first second : Bool) : IO Unit := do
  let some (start,spawn) := extract p | failCase "missing windows"
  let o := fun i => if i == n then first else second
  let m := mutexHandle id
  let a := counter (id+1) 1
  let some (k,r) := run o m a start n [] | failCase "bad setup"
  unless k == n+1+first.toNat do failCase "wrong allocation cursor"
  if !(first && second) then
    let .exit "2" [] := r | failCase "allocation failure retained a local"
    return
  let .more s := r | failCase "expected both handles"
  let some (endAt,.worker 14 35 t u) := run o m a spawn k s | failCase "bad spawn"
  unless endAt == k && t.length == 2 && u.length == 2 &&
      resolve t 12 == some id && resolve u 1 == some id &&
      resolve t 17 == none && resolve u 2 == none do failCase "wrong mutex"
  for (slots,j) in [(t,17),(u,2)] do
    let some (some ⟨v,.atomic,1⟩) := get slots j | failCase "bad counter"
    unless v == id+1 do failCase "changed counter identity"
  let values := ((List.replicate 38 empty).set 16 (number 13 .U64)).set 17 (number 8 .U64)
  let some q := EchoLock.capture p stmt (frame u ⟨values,[],[]⟩) | failCase "missing capture"
  unless q.id == id && q.got == number 13 .U64 && q.put == number 8 .U64 do
    failCase "worker used different cell or values"
  let some (_, .worker 14 35 t' u') := run o m a spawn k t | failCase "repeat spawn"
  unless resolve t' 12 == some id && resolve u' 1 == some id do failCase "lost parent reference"

def main (args : List String) : IO Unit := do
  let [path] := args | failCase "expected Echo Core"
  let bs := (← IO.FS.readBinFile path).data.toList
  unless verifyLock bs do failCase "release not accepted"
  if verifyLock (bs ++ [0]) then failCase "accepted trailing data"
  let some p := EchoLock.decode bs | failCase "missing program"
  let some (stmt,_) := EchoLock.locate p | failCase "missing lock"
  for (id,n) in [(1,0),(7,9),(701,127)] do
    for first in [true,false] do
      for second in [true,false] do exercise p stmt id n first second
  let some f := p.fns[10]? | failCase "entry"
  let some code := f.body | failCase "entry body"
  let some loop := code[21]? | failCase "loop"
  let .While h test inv dec body flag := loop.kind | failCase "loop kind"
  let replace := fun i g => {p with fns := p.fns.set i g}
  let entry := fun xs => replace 10 {f with body := some xs}
  let inside := fun xs => entry (code.set 21 {loop with kind := .While h test inv dec xs flag})
  for i in [23,24,31,32,33,34] do
    let some g := p.fns[i]? | failCase "declaration"
    if check (replace i {g with intrinsic := none}) then failCase "missing intrinsic"
  for i in [31,32,33,34] do
    let some g := p.fns[i]? | failCase "declaration"
    if check (replace i {g with ensures := []}) then failCase "missing contract"
  for i in [9:17] do
    let some s := code[i]? | failCase "setup"
    if check (entry (code.set i {s with site := s.site+1})) then failCase "wrong setup site"
  for i in [10:15] do
    let some s := body[i]? | failCase "launch"
    if check (inside (body.set i {s with site := s.site+1})) then failCase "wrong launch site"
  let some sw := code[15]? | failCase "second switch"
  let .Switch o [someArm,no] := sw.kind | failCase "arms"
  let bad := {sw with kind := .Switch o [someArm,{no with body := no.body.drop 1}]}
  let some spawn := body[14]? | failCase "spawn"
  let swapped := {spawn with kind := .Spawn 35 14 [.Copy 27,.Move 34,.Move 32,.Copy 21]}
  let some child := p.fns[14]? | failCase "closure"
  let some copy := body[10]? | failCase "clone"
  let other := {copy with kind := .Call (some 31) (.Fn 32) [.Shared ⟨17,[]⟩] []}
  if check (entry (code.set 15 bad)) || check (inside (body.set 14 swapped)) ||
      check (replace 14 {child with body := none}) || check (inside (body.set 10 other)) ||
      check (replace 10 {f with effects := [.Thread]}) || check (replace 10 {f with effects := [.Alloc]}) then
    failCase "changed allocation, drop, clone, permissions or spawn"
  IO.println "echo: 12 shared allocation paths, 3 repeated launches and 30 controls OK"
