import EchoPendingExit

open Makoto.S1 Schema Raw.Full EchoCounter Tasks
set_option autoImplicit false
set_option maxRecDepth 8192

private def failCase {α : Type} (s : String) : IO α := throw (IO.userError s)

private def move (m : Service) (u : ServicePool) (i : Nat) (yes : Bool := true)
    (socket : Int := 0) : IO ServicePool := do
  let some (.live t q) := u.tasks.read i | failCase "missing frame"
  match m.dispatch q with
  | .next z => return u.resume i t z
  | .host _ k => return u.resume i t (k (number socket .I64))
  | .spawn tag child k =>
    if !yes then return u.resume i t (k none)
    let x := u.resume i t (k (some u.tasks.next))
    return {x with tasks := x.tasks.push (.live tag child)}
  | .atomic j cell op =>
    let some ⟨.atomic,2,x⟩ := u.cells.read j | failCase "missing counter"
    unless j == 3 && cell == 2 do failCase "cell identity"
    let (z,y) := op.commit (m.wrap cell) x
    return (u.resume i t z).replaceCell j (some ⟨.atomic,cell,y⟩)
  | .ret v =>
    if i == mainId then failCase "unexpected entry return"
    return {u with tasks := u.tasks.put i (some (.done t v))}
  | _ => failCase "unexpected action"

private def equalCount (u : ServicePool) (n : Nat) : IO Unit := do
  let some ⟨.atomic,2,x⟩ := u.cells.read 3 | failCase "lost counter"
  unless x == EchoCounter.word n do failCase "wrong number of completions"

private def schedules (g : Func) : IO Unit := do
  let m := service g 2 3 2
  let mut casesSeen := 0
  let mut stale := 0
  for a in [true,false] do
    for b in [true,false] do
      let mut u := beginPool 3 2
      let mut workers := []
      for yes in [a,b] do
        u ← move m u mainId true (-1)
        let some (.live 10 (.accept _)) := u.tasks.read mainId | failCase "negative descriptor"
        u ← move m u mainId
        let some (.live 10 (.fork _)) := u.tasks.read mainId | failCase "accept zero"
        if yes then workers := u.tasks.next :: workers
        u ← move m u mainId yes
        unless yes do u ← move m u mainId
      let poll ← move m u mainId
      let some (.live 10 (.poll 2)) := poll.tasks.read mainId | failCase "wrong target"
      for order in (if workers.length > 1 then [workers,workers.reverse] else [workers]) do
        for early in [0:order.length+1] do
          for middle in [early:order.length+1] do
            let mut v := poll
            for i in order.take early do v ← move m v i
            equalCount v (2 - order.length + early)
            v ← move m v mainId
            for i in (order.take middle).drop early do v ← move m v i
            v ← move m v mainId
            if early < order.length then
              let some (.live 10 (.park 2)) := v.tasks.read mainId | failCase "premature exit"
              if middle == order.length then stale := stale + 1
              for i in order.drop middle do v ← move m v i
              for i in order do
                v ← move m v i
                v ← move m v i
              v ← move m v mainId
              v ← move m v mainId
              v ← move m v mainId
            equalCount v 2
            let some (.live 10 .stop) := v.tasks.read mainId | failCase "missed exit"
            let .ret x := m.dispatch .stop | failCase "return"
            unless x == number 0 .U8 do failCase "exit status"
            casesSeen := casesSeen + 1
  IO.println s!"{casesSeen} schedules, {stale} stale negative samples"
  let unbounded := service g 0 3 2
  let u := (beginPool 3 2).resume 1 10 (.accept ceiling)
  let v ← move unbounded u 1
  let some (.live 10 (.fork n)) := v.tasks.read 1 | failCase "unlimited shutdown"
  unless n == ceiling && increment (ceiling - 1) == ceiling && closing ceiling n &&
      !closing ceiling (n-1) && !closing 0 n do failCase "limit comparison"
  IO.println "5 saturation and limit checks"

private def controls (p : Schema.Program) (g : Func) : IO Unit := do
  let some code := g.body | failCase "body"
  let some loop := code[21]? | failCase "loop"
  let .While h t inv dec steps k := loop.kind | failCase "loop head"
  let mut edits := 0
  for i in [0:10] do
    let some s := steps[i]? | failCase "missing instruction"
    let bad := {loop with kind := .While h t inv dec (steps.set i {s with site := 77}) k}
    if entryLoop {g with body := some (code.set 21 bad)} then failCase "wrong sites"
    edits := edits + 1
  for (i,bad) in [(0,StmtKind.Let 23 (.Binary .Eq (.Copy 3) (.Const (.Int "0" .U64)))),
      (5,.Let 28 (.Binary .Le (.Copy 27) (.Const (.Int "0" .I64)))),
      (7,.Let 29 (.Binary .Lt (.Copy 22) (.Const (.Int "18446744073709551614" .U64)))),
      (9,.Assign ⟨22,[]⟩ (.Copy 22))] do
    let some s := steps[i]? | failCase "step"
    let alt := {loop with kind := .While h t inv dec (steps.set i {s with kind := bad}) k}
    if entryLoop {g with body := some (code.set 21 alt)} then failCase "accepted edit"
    edits := edits + 1
  for i in [25,28,35,36,37,38] do
    let some fn := p.fns[i]? | failCase "callee"
    if signal {p with fns := p.fns.set i {fn with intrinsic := none}} then failCase "unresolved site"
    edits := edits + 1
  let some child := p.fns[7]? | failCase "service"
  let some b := child.body | failCase "service body"
  let some s := b[9]? | failCase "signal"
  let removed := {child with body := some (b.set 9 {s with kind := .If (.Copy 37) [] []})}
  if signal {p with fns := p.fns.set 7 removed} then failCase "no signal"
  IO.println s!"{edits+1} instruction and declaration edits refused"

def main (args : List String) : IO Unit := do
  let [path] := args | failCase "expected Echo Core"
  let bs := (← IO.FS.readBinFile path).data.toList
  let some p := EchoLock.decode bs | failCase "Core bytes"
  let some g := p.fns[10]? | failCase "entry"
  unless review bs && !review (bs ++ [0]) do failCase "projection"
  schedules g
  controls p g
