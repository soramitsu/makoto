import HostHeapBoundedPackage

/-! Cross-check the loop and the recursive retry at each resource boundary.
    The two draws of a retry are distinct. Either can succeed. -/
open Makoto.S1 Schema Raw Full HostReserve.VC.Bounded
set_option autoImplicit false
set_option maxRecDepth 8192

private def failCase {α : Type} (s : String) : IO α := throw (IO.userError s)
private def obs : HostBox.Obs := fun _ _ => []



private def budget : Budget := ⟨40,3⟩

private def exercise (p : Schema.Program) (i : Nat) (args : List Full.Value)
    (masks : Nat) (cost : Nat → Nat × Nat × Nat × Nat) : IO Nat := do
  let mut count := 0
  for mask in List.range masks do
    let (ticks,moves,draws,depth) := cost mask
    let oracle := fun j : Nat => mask.testBit (j-23)
    let grants := ((List.range' 23 draws).filter oracle).length
    for d in [1,2,3,4] do
      for t in [ticks-1,ticks,ticks+1] do
        for fuel in [moves-1,moves,moves+3] do
          let req : HostBox.Request obs := ⟨i,args,⟨t,d⟩,fuel,oracle,23,
            (fun _ x => Host.fallback obs x.call x.initial),Effects.World.finite [some 2],fun _ => some 99⟩
          let ready := depth ≤ d && ticks ≤ t && moves ≤ fuel
          match HostReserve.enter p req with
          | .success out =>
            let ids := out.value.owners ++ Calls.engine.books out.memory.host.calls
            let peak := (out.history.map fun m => m.host.calls.saved.length).foldl Nat.max 0
            unless ready && out.state.ticks == ticks && out.history.length == moves &&
                out.memory.next == 23+draws && ids.mergeSort == List.range' 1 grants &&
                out.memory.host.calls.saved.isEmpty && peak+1 == depth &&
                out.memory.host.calls.input 0 == some 99 && out.memory.host.world.input 0 == some 2 do
              failCase s!"unexpected completion {i}/{mask}/{d}/{t}/{fuel}"
          | .rejected .limit .. =>
            if ready then failCase s!"unexpected limit {i}/{mask}/{d}/{t}/{fuel}"
          | .rejected .. => failCase s!"unexpected fault {i}/{mask}/{d}/{t}/{fuel}"
          count := count+1
  return count

private def edits (p : Schema.Program) (i : Nat) (f : Func) (cases : List Block) : IO Nat := do
  for code in cases do
    let g := {f with body := some code}
    if row {p with fns := p.fns.set i g} 12 budget g i then failCase s!"body edit {i}"
  return cases.length

private def wrong (s : Stmt) := {s with kind := .Return (some (.Const (.Int "8" .U8)))}

private def retry (p : Schema.Program) (i : Nat) (f : Func) (code : Block) : IO Nat := do
  let [call,sw,test,cond,last] := code | failCase "retry shape"
  let .Switch o [yes,no] := sw.kind | failCase "switch"
  let .If flag (again::tail) other := cond.kind | failCase "if"
  let .Call dst callee _ [] := again.kind | failCase "call"
  let change := fun k => {cond with kind := .If flag ({again with kind := k}::tail) other}
  let bad := {yes with body := yes.body.dropLast ++ [wrong last]}
  edits p i f [
    [call,{sw with kind := .Switch o [bad,no]},test,cond,last],
    [call,sw,test,cond,wrong last],
    [call,sw,test,change (.Call dst callee [.Value (.Copy 0)] []),last],
    [call,sw,test,change (.Call dst callee [] []),last]]

private def loop (p : Schema.Program) (i : Nat) (f : Func) (code : Block) : IO Nat := do
  let [a,b,c,w,last] := code | failCase "loop shape"
  let .While hd cond inv dec body unroll := w.kind | failCase "while"
  let change := fun k xs => [a,b,c,{w with kind := .While hd k inv dec xs unroll},last]
  edits p i f [
    change (.Const (.Bool true)) body,
    change cond ({w with kind := .Break 1}::body),
    change cond ({w with kind := .Continue 1}::body),
    [a,b,c,w,wrong last]]

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected loopbox Core"
  let bs := (← IO.FS.readBinFile path).data.toList
  let some p := verify bs 12 budget | failCase "package"
  let mut count := 0
  let mut checks := 0
  let mut mutations := 0
  let mut inputs := 0
  for (f,i) in p.fns.zipIdx do
    if let some code := f.body then
      if f.ensures.isEmpty then
        unless (HostReserve.StaticBox.Early.measure p f 12).isSome do failCase "static body"
      else
        let mut width := 1
        for d in f.locals.take f.params.length do
          let some values := domain d.ty | failCase "domain"
          width := width * values.length
        inputs := inputs + width
      match f.name.name with
      | "helper" =>
        checks := checks + (← exercise p i [number 19 .I64] 2 fun _ => (2,2,1,1))
        mutations := mutations + (← edits p i f [code.dropLast])
      | "retry" =>
        for n in [0,1,255] do
          checks := checks + (← exercise p i [number n .U8] 4 fun mask =>
            if mask.testBit 0 then (6,6,1,2)
            else if n == 0 then (7,9,1,2)
            else if mask.testBit 1 then (14,15,2,3)
            else (15,18,2,3))
        mutations := mutations + (← retry p i f code)
      | "tries" =>
        checks := checks + (← exercise p i [bit true] 8 fun _ => (17,19,1,2))
        checks := checks + (← exercise p i [bit false] 8 fun _ => (40,57,3,2))
        mutations := mutations + (← loop p i f code)
      | "signed" =>
        checks := checks + (← exercise p i [number (-128) .I8,Full.unit] 1 fun _ => (3,3,0,1))
        checks := checks + (← exercise p i [number 127 .I8,Full.unit] 1 fun _ => (3,4,0,1))
        let some last := code.getLast? | failCase "empty body"
        let bad := {last with kind := .Return (some (.Const (.Bool false)))}
        mutations := mutations + (← edits p i f [code.dropLast ++ [bad]])
        let decl::tail := f.locals | failCase "parameter"
        let g := {f with locals := {decl with ty := .Int .I64}::tail}
        if row {p with fns := p.fns.set i g} 12 budget g i then failCase "unsupported domain"
        mutations := mutations+1
      | "main" =>
        checks := checks + (← exercise p i [] 1 fun _ => (1,1,0,1))
      | _ => failCase "unexpected definition"
      count := count + 1
  let some first := p.fns[0]? | failCase "missing builtin"
  let reader := {first with
    name := ⟨"@builtin","read_byte"⟩,params := [],locals := [],
    ret := .Option (.Int .U8),intrinsic := some .ReadByte}
  let changed := {p with fns := reader::p.fns}
  unless Calls.byteDecl reader && !closed changed && !accepts changed 12 budget do
    failCase "byte reader"
  mutations := mutations+1
  unless count == 5 && inputs == 514 && checks == 1188 && mutations == 12 && !accepts p 12 ⟨39,3⟩ &&
      !accepts p 12 ⟨40,2⟩ && (verify (bs ++ [0]) 12 budget).isNone &&
      (verify bs.tail 12 budget).isNone && (HostReserve.StaticBox.Early.verify bs 12).isNone do
    failCase s!"package controls {count}/{checks}/{mutations}"
  IO.println "Bounded box calls, 5 bodies, 514 finite inputs, 1188 budget checks, 12 edits, previous checker, 2 budget and 2 byte controls"
