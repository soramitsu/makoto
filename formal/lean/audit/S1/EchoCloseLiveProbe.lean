import EchoCloseLiveWake

/-! The scratch value in local 32 is intentionally stale. It has no
    owners and the suffix never reads it. Supply an old atomic word,
    including the largest possible value, at the scheduler boundary. -/
open Makoto.S1 Schema Raw Full Goal HostLive
set_option autoImplicit false
set_option maxRecDepth 8192
private def failCase {α : Type} (s : String) : IO α := throw (IO.userError s)
private def obs : Machine.Obs := fun _ _ => []
private def tape (status : Int) : Machine.Tape obs := fun i a =>
  let r : Host.Reply := ⟨if i == 0 then status else -2,[]⟩
  if ok : Host.Admitted obs a.call a.initial r then ⟨r,ok⟩ else Host.fallback obs a.call a.initial

private def trial (p : Schema.Program) (f : Func) (code : Block) (parent status old : Int)
    (nested : Bool) : IO Unit := do
  let locals := (List.replicate f.locals.length Full.empty).set 0 (number 17 .I64)
  let locals := (locals.set 3 (number parent .U64)).set 32 (Full.bit false)
  let locals := if nested then locals.set 33 (number (-3) .I64) else locals
  let s : Store := ⟨locals,[73],[⟨4,[],20,4096,0⟩]⟩
  unless !typed p f s && EchoClose.liveSlots s 17 parent do failCase "stale unused slot"
  let holder : Full.Value := .node (.box 29) [Full.unit]
  let mutants := [{s with locals := locals.take 37}, {s with locals := locals.set 0 Full.empty},
    {s with locals := locals.set 3 (number parent .I64)}, {s with locals := locals.set 32 holder},
    {s with locals := locals.set 33 (Full.bit true)}, {s with tickets := [⟨4,[],33,4096,0⟩]}]
  for changed in mutants do
    if EchoClose.liveSlots changed 17 parent then failCase "invalid live inputs"
  let big : Int := 2^63
  if EchoClose.liveSlots {s with locals := locals.set 0 (number big .I64)} big parent then
    failCase "invalid socket"
  let up : Calls.Act := ⟨14,⟨[],[91],[]⟩,[],[],none⟩
  let m : Calls.State := ⟨⟨7,s,[],[],none⟩,Calls.noInput,if nested then [up] else [],2⟩
  let mut ctx : Machine.Memory obs := ⟨m,Effects.World.finite [some 17],tape status⟩
  let mut drops := []
  let mut returned := false
  for stmt in code.drop 4 do
    if stmt.site == 52 then
      let some fetched := Full.assign ctx.calls.live.store ⟨35,[]⟩ (number old .U64)
        | failCase "atomic result slot"
      ctx := {ctx with calls := Machine.put ctx.calls fetched}
      continue
    if stmt.site == 57 || stmt.site == 58 then
      let some slot := EchoClose.dropSlot f (if stmt.site == 57 then 2 else 1)
        | failCase "drop projection"
      drops := drops ++ [slot]
      continue
    if stmt.site == 59 then
      let out := ctx.calls.live.store
      unless out.locals[32]? == some (Full.bit false) && out.locals[33]? == some (number status .I64) &&
          out.locals[34]? == some (number status .I64) && out.locals[36]? == some (number old .U64) &&
          out.locals[37]? == some (Full.bit (parent != 0)) && out.inventory == [73] &&
          out.tickets == s.tickets do failCase "live slot results"
    let .ok d := Machine.perform p ctx stmt.kind | failCase s!"ordinary step {stmt.site}"
    if stmt.site == 55 then
      unless d.advice.condition == (parent != 0) do failCase "wake decision"
    if stmt.site == 59 then
      if nested then
        unless d.result.isNone && d.data.calls.live.fid == 14 && d.data.calls.room == 3 &&
            d.data.calls.live.store.retired == [73,91] do failCase "nested answer"
      else
        unless d.result == some Full.unit && Calls.finish p d.data.calls Full.unit do
          failCase "root return"
      returned := true
    ctx := d.data
  unless returned && drops == [2,1] && ctx.world.history == [.net] &&
      (ctx.tape 0 (EchoClose.net 17)).val.status == -2 do failCase "return and effects"

def main (paths : List String) : IO Unit := do
  let [file] := paths | failCase "expected echo.json"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := EchoLock.decode bs | failCase "decode"
  let some f := p.fns[7]? | failCase "worker"
  let some code := f.body | failCase "body"
  unless EchoExit.verify p do failCase "unrecognized release"
  for nested in [true,false] do
    for parent in [0,1] do
      trial p f code parent 0 0 nested
      trial p f code parent (-4095) (2^64-1) nested
  IO.println ("Echo live close, 8 root and nested returns with stale unused data, " ++
    "7 invalid live-slot controls rejected")
