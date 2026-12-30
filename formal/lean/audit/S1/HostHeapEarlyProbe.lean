import HostHeapEarlyCertified

/-! Validate the return site that execution actually reaches. A direct
    return leaves its branch on the control stack. A normal exit costs
    one uncharged pop per completed arm, including in a callee. -/
open Makoto.S1 Schema Raw Full HostReserve.StaticBox.Early
set_option autoImplicit false
set_option maxRecDepth 8192

private def failCase {α : Type} (s : String) : IO α := throw (IO.userError s)
private def obs : HostBox.Obs := fun _ _ => []

private def exercise (p : Schema.Program) (i : Nat) (args : List Full.Value)
    (ticks draws depth pops : Nat) (first : Option Bool := none) : IO Unit := do
  let moves := ticks+pops
  for mask in List.range 4 do
    let oracle := fun j : Nat => mask.testBit (j-23)
    if first.any (· != oracle 23) then continue
    let grants := ((List.range' 23 draws).filter oracle).length
    for d in [1,2,3] do
      for t in [ticks-1,ticks,ticks+1] do
        for fuel in [moves-1,moves,moves+3] do
          let req : HostBox.Request obs := ⟨i,args,⟨t,d⟩,fuel,oracle,23,
            (fun _ a => Host.fallback obs a.call a.initial),Effects.World.finite [],Calls.noInput⟩
          let ready := depth ≤ d && ticks ≤ t && moves ≤ fuel
          match HostReserve.enter p req with
          | .success out =>
            let ids := out.value.owners ++ Calls.engine.books out.memory.host.calls
            unless ready && out.state.ticks == ticks && out.history.length == moves &&
                out.memory.next == 23+draws && ids.mergeSort == List.range' 1 grants &&
                out.memory.host.calls.saved.isEmpty &&
                (out.history.any fun m => !m.host.calls.saved.isEmpty) == (depth == 2) do
              failCase s!"unexpected completion {i}/{mask}/{d}/{t}/{fuel}"
          | .rejected .limit .. =>
            if ready then failCase s!"unexpected limit {i}/{mask}/{d}/{t}/{fuel}"
          | .rejected .. => failCase s!"unexpected fault {i}/{mask}/{d}/{t}/{fuel}"

private def edits (p : Schema.Program) (i : Nat) (f : Func) (code : Block) : IO Unit := do
  let ⟨.If cond yes no,site,sp⟩::tail := code | failCase "test"
  let wrong : Stmt := ⟨.Return (some (.Const (.Bool true))),site,sp⟩
  let early : Stmt := ⟨.If cond (yes.dropLast ++ [wrong]) no,site,sp⟩
  let abrupt : Stmt := ⟨.If cond [⟨.Break 0,site,sp⟩] no,site,sp⟩
  let rest := tail.dropLast ++ [wrong]
  for body in [early::tail,abrupt::tail,code.dropLast,code.take 1 ++ rest,
      [⟨.If cond yes [⟨.Continue 0,site,sp⟩],site,sp⟩] ++ tail] do
    if accepts {p with fns := p.fns.set i {f with body := some body}} 12 then
      failCase s!"missed return {i}"

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected earlybox Core"
  let bs := (← IO.FS.readBinFile path).data.toList
  let some p := verify bs 12 | failCase "package"
  let mut count := 0
  for (f,i) in p.fns.zipIdx do
    if let some code := f.body then
      let some cost := measure p f 12 | failCase "body"
      let n := number 19 .I64
      let expected ← match f.name.name with
        | "choose" => do
          exercise p i [bit true,n] 3 1 1 0
          exercise p i [bit false,n] 6 2 1 1
          edits p i f code
          pure (6,2,1)
        | "relay" => do
          exercise p i [bit true,bit true,n] 10 2 2 1
          exercise p i [bit true,bit false,n] 7 1 2 2
          exercise p i [bit false,bit true,n] 6 1 2 0
          exercise p i [bit false,bit false,n] 9 2 2 1
          edits p i f code
          pure (10,2,2)
        | "pick" => do
          exercise p i [n] 5 2 1 0 (some true)
          exercise p i [n] 4 2 1 1 (some false)
          pure (5,2,1)
        | "main" => do
          exercise p i [] 1 0 1 0
          pure (1,0,1)
        | _ => failCase "unexpected definition"
      unless (cost.ticks,cost.draws,cost.depth) == expected do failCase "bound"
      count := count + 1
  unless count == 4 && (verify bs 11).isNone && (verify (bs ++ [0]) 12).isNone &&
      (verify bs.tail 12).isNone && (HostReserve.StaticBox.Fork.verify bs 12).isNone do
    failCase "package controls"
  IO.println "Early box returns, 4 bodies, 864 budget checks, 10 return and continuation edits, previous checker, scan and 2 byte controls"
