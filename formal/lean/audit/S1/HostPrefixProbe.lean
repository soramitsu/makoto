import HostPrefixProof
open Makoto.S1 HostPrefix HostLive
set_option autoImplicit false
set_option maxHeartbeats 3000000

private def observe : Machine.Obs := fun _ _ => List.replicate 96 31

private def candidate (r : Host.Reply) : Machine.Tape observe := fun _ a =>
  if h : Host.Admitted observe a.call a.initial r then ⟨r,h⟩
  else Host.fallback observe a.call a.initial

private def failCheck {α : Type} (s : String) : IO α := throw (IO.userError s)

def main (args : List String) : IO Unit := do
  let [path] := args | failCheck "expected crypto.json"
  let bs := (← IO.FS.readBinFile path).data.toList
  unless HostPrefix.Specification.checkBytes bs do failCheck "missing checked prefix caller"
  let some p := HostPrefix.read bs | failCheck "invalid Core"
  let some f := p.fns[7]? | failCheck "missing function"
  let change := fun fn => {p with fns := p.fns.set 7 fn}
  let altered := fun k => change {f with body := some [⟨k,0,span⟩,ret]}
  for other in [change {f with params := []}, change {f with locals := f.locals.reverse},
      change {f with ret := .Bool}, change {f with effects := [.Fs]},
      change {f with body := some body.reverse}, {p with consts := []},
      altered (.Call (some 3) (.Fn 10) HostPrefix.args []),
      altered (.Call (some 4) (.Fn 10) (HostPrefix.args.set 5 (.Mut ⟨2,[]⟩)) []),
      altered (.Call (some 4) (.Fn 10) (HostPrefix.args.set 2 (.Value (.Const (.Int "4" .Usize)))) []),
      altered (.Call (some 4) (.Fn 7) HostPrefix.args [])] do
    if HostPrefix.accepts other then failCheck "accepted changed declaration or instruction"
  let some pre := f.requires.head? | failCheck "no precondition"
  for fn in [{f with requires := []}, {f with ensures := []}, {f with ensures := f.ensures.reverse},
      {f with requires := f.ensures}, {f with ensures := pre :: f.ensures},
      {f with ensures := f.ensures.drop 1}] do
    if HostPrefix.Specification.check (change fn) then failCheck "accepted changed contract"
  for (_,i) in f.ensures.zipIdx do
    if HostPrefix.Specification.check (change {f with ensures := f.ensures.set i pre}) then
      failCheck "accepted replaced guarantee"
  let w := Effects.World.finite [some 42]
  let key : Host.Bytes := [8]
  let message : Host.Bytes := [1,2,3,4]
  let domain : Host.Bytes := [9]
  let mut count := 0
  for n in [0,1,95,96,97,128] do
    let before : Host.Bytes := List.replicate n 7
    for (code,b) in [(-4095,32),(96,31),(96,29)] do
      let r : Host.Reply := ⟨code,List.replicate 96 b⟩
      let some (.success ans) :=
        run p (values key message domain before) w (candidate r) | failCheck "prefix execution failed"
      let expected : Int := if code == 96 && (n < 96 || b != 31) then -1 else code
      let data := if n < 96 then before else
        List.replicate 96 (if expected == -1 then 0 else b) ++ before.drop 96
      unless ans.value == Raw.Full.number expected .I64 &&
          ans.memory.calls.live.store.locals == (written key message domain data expected).locals &&
          ans.state.ticks == 2 && ans.history.length == 2 && ans.memory.world.history.isEmpty do
        failCheck s!"incorrect output at length {n} for status {code} and byte {b}"
      count := count + 1
  IO.println s!"crypto: {count} sign_prefix returns and 10 declaration and 10 contract refusals OK"
