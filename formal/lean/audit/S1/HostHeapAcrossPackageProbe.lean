import HostHeapAcrossPackage

/-! Check all five bodies, including calls with nonempty incoming
    ownership. Compare each time and depth bound to the mixed driver. -/
open Makoto.S1 Schema Raw Full HostReserve.StaticBox.Across
set_option autoImplicit false
set_option maxRecDepth 8192

private def failCase {α : Type} (s : String) : IO α := throw (IO.userError s)
private def obs : HostBox.Obs := fun _ _ => []

private def exercise (p : Schema.Program) (i : Nat) (f : Func)
    (ticks draws depth : Nat) : IO Unit := do
  let some cost := measure p f 8 | failCase "body cost"
  unless cost.ticks == ticks && cost.depth == depth && cost.draws == draws do failCase "cost"
  let held := f.name.name == "pair" || f.name.name == "stage"
  let args := if held then [Full.Value.node .some [.node (.box 211) [number 41 .I64]]]
    else if f.name.name == "main" then [] else [number 41 .I64]
  for answer in [false,true] do
    for d in [1,2,3,4,5] do
      for t in [ticks-1,ticks,ticks+1] do
        for fuel in [ticks-1,ticks,ticks+3] do
          let req : HostBox.Request obs := ⟨i,args,⟨t,d⟩,fuel,fun _ => answer,23,
            (fun _ a => Host.fallback obs a.call a.initial),Effects.World.finite [],Calls.noInput⟩
          let ready := depth ≤ d && ticks ≤ t && ticks ≤ fuel
          match HostReserve.enter p req with
          | .success out =>
            let owned := if held then [211] else []
            let issued := if answer then List.range' (if held then 212 else 1) draws else []
            let ids := out.value.owners ++ Calls.engine.books out.memory.host.calls
            unless ready && out.state.ticks == ticks && out.memory.next == 23+draws &&
                ids.mergeSort == owned ++ issued do failCase s!"unexpected completion {i}"
          | .rejected .limit .. => if ready then failCase "unexpected limit"
          | .rejected .. => failCase s!"unexpected fault {i}"

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected deep call Core"
  let bs := (← IO.FS.readBinFile path).data.toList
  let some p := verify bs 8 | failCase "package"
  let some builtin := p.fns.find? fun g => !g.ensures.isEmpty | failCase "missing clauses"
  let mut count := 0
  for (f,i) in p.fns.zipIdx do
    if f.body.isSome then
      let (ticks,draws,depth) ← match f.name.name with
        | "pair" => pure (3,2,1)
        | "stage" => pure (6,3,2)
        | "prepare" => pure (9,4,3)
        | "deep" => pure (14,5,4)
        | "main" => pure (1,0,1)
        | _ => failCase "unexpected definition"
      exercise p i f ticks draws depth
      for bad in [{f with body := some []}, {f with ensures := builtin.ensures},
          {f with intrinsic := some (.Heap .BoxTryNew)}, {f with intrinsic := some (.Host .Sleep)}] do
        if accepts {p with fns := p.fns.set i bad} 8 then failCase "unchecked definition"
      count := count + 1
  unless count == 5 && (verify bs 7).isNone && (verify (bs ++ [0]) 8).isNone &&
      (verify bs.tail 8).isNone do failCase "package controls"
  IO.println "Deep package, 5 bodies, 450 budget checks, 20 edits, scan cutoff and 2 byte changes rejected"
