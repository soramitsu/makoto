import HostHeapForkPackage

/-! Exercise the short and long arms independently at a nonzero
    allocation cursor. Compare the computed worst case to individual
    costs, including one free pop per executed test. -/
open Makoto.S1 Schema Raw Full HostReserve.StaticBox.Fork
set_option autoImplicit false
set_option maxRecDepth 8192

private def failCase {α : Type} (s : String) : IO α := throw (IO.userError s)
private def obs : HostBox.Obs := fun _ _ => []

private def exercise (p : Schema.Program) (i : Nat) (args : List Full.Value)
    (ticks draws depth pops : Nat) (first : Option Bool := none) : IO Unit := do
  let moves := ticks+pops
  for mask in List.range 8 do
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
                out.memory.next == 23+draws && ids.mergeSort == List.range' 1 grants do
              failCase s!"unexpected completion {i}/{mask}/{d}/{t}/{fuel}"
          | .rejected .limit .. =>
            if ready then failCase s!"unexpected limit {i}/{mask}/{d}/{t}/{fuel}"
          | .rejected .. => failCase s!"unexpected fault {i}/{mask}/{d}/{t}/{fuel}"

private def changes (p : Schema.Program) (i : Nat) (f : Func) (code : Block) : IO Unit := do
  let ⟨.If cond yes no,site,loc⟩::tail := code | failCase "conditional"
  for op in [StmtKind.If (.Copy 99) yes no,.If (.Const (.Int "1" .I64)) yes no,
      .If cond yes.dropLast no,.If cond yes no.dropLast,
      .If cond [⟨.Break 0,site,loc⟩] no,.If cond yes [⟨.Continue 0,site,loc⟩]] do
    let bad := {f with body := some (⟨op,site,loc⟩::tail)}
    if accepts {p with fns := p.fns.set i bad} 8 then failCase s!"unchecked arm {i}"

private def editMatch (p : Schema.Program) (i : Nat) (f : Func) (code : Block) : IO Unit := do
  let head::⟨.Switch arg [x,y],site,loc⟩::tail := code | failCase "switch"
  for op in [StmtKind.Switch arg [x],.Switch arg [y],.Switch arg [],
      .Switch (.Move 99) [x,y],.Switch arg [{x with pattern := .Bind 1 []},y],
      .Switch arg [x,{y with body := y.body.dropLast}]] do
    let bad := {f with body := some (head::⟨op,site,loc⟩::tail)}
    if accepts {p with fns := p.fns.set i bad} 8 then failCase s!"unchecked match {i}"

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected forkbox Core"
  let bs := (← IO.FS.readBinFile path).data.toList
  let some p := verify bs 8 | failCase "package"
  let mut count := 0
  for (f,i) in p.fns.zipIdx do
    if let some code := f.body then
      let some cost := measure p f 8 | failCase "body"
      let n := number 19 .I64
      let expected ← match f.name.name with
        | "branch" => do
          for flag in [false,true] do
            exercise p i [bit flag,n] (if flag then 7 else 4) (if flag then 2 else 1) 1 1
          changes p i f code
          pure (7,2,1)
        | "nested" => do
          for x in [false,true] do
            for y in [false,true] do
              let args := [bit x,bit y,n]
              if !x then exercise p i args 6 2 1 1
              else if y then exercise p i args 13 3 2 2
              else exercise p i args 10 2 2 2
          changes p i f code
          pure (13,3,2)
        | "switched" => do
          exercise p i [n] 6 2 1 1 (some true)
          exercise p i [n] 8 3 1 1 (some false)
          editMatch p i f code
          pure (8,3,1)
        | "main" => do
          exercise p i [] 1 0 1 0
          pure (1,0,1)
        | _ => failCase "unexpected definition"
      unless (cost.ticks,cost.draws,cost.depth) == expected do failCase "bound"
      count := count + 1
  unless count == 4 && (verify bs 7).isNone && (verify (bs ++ [0]) 8).isNone &&
      (verify bs.tail 8).isNone do failCase "package controls"
  IO.println "Box branches, 4 bodies, 1728 budget checks, 18 branch mutations, short scan and 2 byte changes rejected"
