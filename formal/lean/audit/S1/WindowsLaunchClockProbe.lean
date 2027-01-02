import WindowsLaunchClockCheck

/-! Preserve the actual clock statuses for Files. The allocation and
    scheduler streams deliberately differ from the host replies. -/
open Makoto.S1 Schema Cooperative Network Raw.Full Typed
open LaunchTape (script)
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

private def fail {α : Type} (msg : String) : IO α := throw (IO.userError msg)
private def codes : Codes Raw.Full.Value := ⟨number 0 .I64,bit true,bit false⟩
private def obs : HostBox.Obs := fun _ _ => []
private def sameLog (x y : List (Nat × Network.Reply Raw.Full.Value)) : Bool :=
  match x,y with
  | [],[] => true
  | (i,.data a)::xs,(j,.data b)::ys => i == j && a == b && sameLog xs ys
  | _,_ => false


private def request (first second status : Int) (value : Fin 256) : HostBox.Request obs :=
  let replies : List Host.Reply :=
    [⟨4,[65,0,67,255]⟩,⟨4,[69,78,86,10]⟩,⟨12345,[]⟩,⟨first,[]⟩,⟨status,[]⟩,⟨second,[]⟩,
     ⟨23,[]⟩,⟨1,[]⟩,⟨1,[value]⟩,⟨0,[]⟩]
  let tape : HostLive.Machine.Tape obs := fun i a =>
    let r := replies[i]?.getD ⟨-4094,[]⟩
    if ok : Host.Admitted obs a.call a.initial r then ⟨r,ok⟩ else Host.fallback obs a.call a.initial
  ⟨7,[],⟨68,3⟩,78,fun _ => true,17,tape,Effects.World.finite [some 51],Calls.noInput⟩

private def run {C : Type} (cur : Raw.Cursor C) (p : Program) (req : HostBox.Request obs)
    (xs : List (Network.Answer Raw.Full.Value)) (v : Raw.Full.Value)
    (ticks : Nat) (meter : Clock.Meter) (seed : Seed) : IO Unit := do
  let play := fun fuel => Draws.play cur p req.budget codes fuel (script xs)
    (Network.initial cur p req.fid seed) (fun i => i == 17) 23
  for n in [xs.length,xs.length+13] do
    let some z := play n | fail "draws"
    let .returned got := z.state.pool.stop | fail "exit"
    let .done := z.rest 1 | fail "residual input"
    unless got == v && z.state.pool.spent == ticks && z.state.pool.now == meter.now &&
        sameLog z.state.pool.log meter.log && z.state.pool.seed == seed && z.bits.isEmpty &&
        z.order == List.replicate xs.length 1 do fail "clock observation"
  if (play (xs.length-1)).isSome then fail "short tape"

def main (args : List String) : IO Unit := do
  let [file] := args.filter (·.endsWith "files.json") | fail "Files"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some decoded := Raw.decodeAll bs | fail "decode"
  unless decoded.package == "files" && decoded.entry == some 7 && !noTimers decoded do
    fail "missing timer case"
  for (first,second,value) in ([(90,95,37),(90,91,39),(10,900,37),(200,3,37),(200,200,37)] :
      List (Int × Int × Fin 256)) do
    let req := request first second 0 value
    let some (p,out,rs,meter) := LaunchTape.Timed.check bs 64 codes req | fail "approval"
    let xs := Clock.answers unit out.value rs out.choices
    let disk := second > first
    let expected := number (if !disk then 5 else if value == 37 then 0 else 2) .U8
    unless out.value == expected && xs.length == (if disk then 78 else 37) &&
        out.state.ticks == (if disk then 68 else 33) && meter.log.length == 3 do fail "typed result"
    let some [z] := Draws.tree Raw.machine p req.budget codes xs.length (script xs)
      (Network.initial Raw.machine p 7 0) | fail "single schedule"
    unless sameLog z.state.pool.log meter.log && z.bits.isEmpty do fail "tree"
    for seed in ([0,197] : List Seed) do
      run Raw.machine p req xs expected out.state.ticks meter seed
      run Raw.source p req xs expected out.state.ticks meter seed
    if (LaunchTape.Timed.check bs 64 {codes with ok := unit} req).isSome then fail "wrong wake code"
    let bad := request first second (-13) value
    let .success _ := HostReserve.enter decoded bad | fail "expected a typed return"
    if (LaunchTape.Timed.check bs 64 codes bad).isSome then fail "incompatible wake"
  IO.println "Five Files schedules matched 40 clock replays on both cursors."
  IO.println "Rejected 20 short replays, five wrong codes and five incompatible wake replies."
