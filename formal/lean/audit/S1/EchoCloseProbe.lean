import EchoCloseRun
import HostReadyInputs

/-! The released instructions, both arms, closing replies, task metadata
    and the existing projected worker counter. -/
open Makoto.S1 Schema Raw HostLive HostLive.Samples EchoClose EchoCounter EchoWake
open Full hiding word
set_option autoImplicit false
set_option maxRecDepth 8192

private def obs : Host.Observe Inputs := fun _ _ => []

private def inputs (fd task : Int) : Store :=
  ⟨[number fd .I64,empty,empty,word task] ++ List.replicate 34 empty,[],[]⟩

private def exampleRun (p : Schema.Program) (f g : Func) (code : Raw.Block)
    (fd task old status : Int) : IO Unit := do
  let s := inputs fd task
  let w := Effects.World.finite [some 91]
  let some [a,b,c,d,e,j,da,dm,ret] := f.body.map (·.drop 4) | failCase "suffix"
  let some site := prepare p f s a.kind | failCase "network request"
  unless typed p f s && site.op == .NetClose && site.actuals == [.scalar .I64 fd] &&
      site.dst == 33 && site.callee == 28 do failCase "socket"
  let some (x,u) := HostLive.step p f a.kind obs s w ⟨status,[]⟩ | failCase "network close"
  unless typed p f x && u.history == [.net] && u.input 0 == some 91 do failCase "charge"
  let .ok y := Calls.inside f x b.kind | failCase "copy status"
  let mutex : SharedCells.Handle := ⟨2,.mutex,1⟩
  let counter := EchoShared.counter 3 2
  let some (.service,3) := EchoCounter.resolve (EchoShared.worker mutex counter) 2 c
    | failCase "counter handle"
  let ctx : Context := ⟨g,1,3,2,10⟩
  let pool := (beginPool 3 2).resume 1 10 (.poll 1)
  let pool := {pool with tasks := pool.tasks.push (.live 14 .serve)}
  let pool := pool.replaceCell 3 (some ⟨.atomic,2,word old⟩)
  let next := served ctx pool 2 14 old
  let some ⟨.atomic,2,v⟩ := next.cells.read 3 | failCase "cell kind"
  unless v == word ((old+1) % 18446744073709551616) do failCase "fetch-add"
  let some z := Full.assign y.data ⟨35,[]⟩ (word old) | failCase "store old word"
  let .ok m := Calls.inside f z d.kind | failCase "copy old word"
  let .ok q := Calls.inside f m.data e.kind | failCase "test task"
  let .ok branchResult := Calls.inside f q.data j.kind | failCase "choose arm"
  let wake := task != 0
  let .enter arm := Raw.plan p branchResult.advice j | failCase "arm"
  unless branchResult.advice.condition == wake && arm.map (·.site) == (if wake then [56] else []) do
    failCase "notification"
  if wake then
    let codes : Cooperative.Codes EchoCounter.V := ⟨number 0 .I64,number (-1) .I64,number 1 .I64⟩
    let unparked := Cooperative.unpark codes (statusOf codes .waiting)
    unless unparked.wake == some codes.ok do failCase "wake"
  for u in [y.data,z,m.data,q.data] do
    unless typed p f u do failCase "typed intermediates"
  unless q.data.locals.drop 33 ==
      [number status .I64,number status .I64,word old,word old,bit wake] do
    failCase "written values"
  let table := handles mutex counter
  let some 2 := FixedSlots.dropping f da.kind | failCase "atomic drop"
  let some 1 := FixedSlots.dropping f dm.kind | failCase "mutex drop"
  let after := FixedSlots.update (FixedSlots.update table (some 2)) (some 1)
  if (after 1).isSome || (after 2).isSome then failCase "retained handle"
  let .ok result := Calls.inside f q.data ret.kind | failCase "return"
  unless result.result == some Full.unit && walk p f code wake &&
      Calls.finish p (Calls.boot f 7 result.data ⟨cost wake,1⟩) Full.unit do failCase "return control"

private def reject (p : Schema.Program) (f : Func) (code : Raw.Block) : IO Unit := do
  let some [a,_,c,_,_,j,da,_,_] := f.body.map (·.drop 4) | failCase "worker"
  let s := inputs 5 1
  let w := Effects.World.finite []
  for r in [Host.Reply.mk 1 [],⟨-4096,[]⟩,⟨0,[1]⟩] do
    if (HostLive.step p f a.kind obs s w r).isSome then failCase "bad close reply"
  let badSocket := {s with locals := s.locals.set 0 empty}
  if (prepare p f badSocket a.kind).isSome then failCase "missing socket"
  let wrong := {s with locals := s.locals.set 33 (word 1)}
  if (prepare p f wrong a.kind).isSome then failCase "bad output"
  let mu : SharedCells.Handle := ⟨2,.mutex,1⟩
  if (EchoCounter.resolve (EchoShared.worker mu mu) 2 c).isSome then failCase "wrong handle"
  for (i,stmt) in [(4,{a with kind := .Call (some 33) (.Fn 28) [.Value (.Copy 3)] []}),
      (6,{c with site := 50}),(9,{j with kind := .If (.Copy 37) [] []}),(11,da)] do
    let changed := {f with body := some (code.set i stmt)}
    if EchoClose.accepts {p with fns := p.fns.set 7 changed} then failCase "accepted edit"
  for wake in [true,false] do
    if (path p f ⟨cost wake - 1,1⟩ (atExit code) (choicesFor wake)).isSome then
      failCase "short step budget"
    if (path p f ⟨cost wake,1⟩ (atExit code) (choicesFor wake).dropLast).isSome then
      failCase "short trace"

def main (args : List String) : IO Unit := do
  let [file] := args | failCase "expected Echo"
  let bytes := (← IO.FS.readBinFile file).data.toList
  let some p := EchoLock.decode bytes | failCase "decode"
  let some f := p.fns[7]? | failCase "connection worker"
  let some g := p.fns[10]? | failCase "entry"
  let some code := f.body | failCase "worker body"
  unless EchoClose.verify bytes do failCase "worker closing check"
  let mut n := 0
  for socket in [0,7,9223372036854775807] do
    for task in [0,1] do
      for x in [0,1,18446744073709551615] do
        for status in [0,-1,-4095] do
          exampleRun p f g code socket task x status
          n := n+1
  reject p f code
  unless n == 54 do failCase "coverage"
  IO.println "Echo worker close 54 traces, 2 arms, 14 rejected controls"
