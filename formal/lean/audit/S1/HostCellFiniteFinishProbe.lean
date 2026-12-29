import HostCellFiniteFinish

/-! Repeat the raw run with a single allowance set before entry.
    Feed the control machine only advice recovered from this execution. -/
open Makoto.S1 Raw Full Goal HostLive StaticFlow CellStep Mutex Accept
open Mutex.Accept.Finite HostReserve.VC.Package.Echo.Parent
set_option autoImplicit false
set_option maxRecDepth 8192

def recording (p : Schema.Program) (f : Schema.Func) (s : Chain) (g : Start) :
    Option (Raw.Config Raw.Window × List Raw.Advice) := do
  let c ← Raw.beginAt Raw.machine p 10
  let m ← Calls.prepare p f []
  let initial := HostBox.start (Finite.input Finite.budget 256 grant) f m
  let collect := Finite.Trace.collect p grant f
  let v := s.success grant
  let q ← runPathAt Finite.budget p f [25,26] v
  let closed ← Finite.identify p Finite.scheduler q
  let (h,_,z) ← Finite.acceptOne p f q
  let (_,t) ← Detach.turn p (back z Detach.childId)
  let (r,_) ← Detach.shutdown p f t
  let u := Detach.resume p g 1
  let tape := collect 91 c initial ++ Fuel.group ++ Fuel.group ++
    collect 2 v.ctrl v.data ++ [({} : Raw.Advice)] ++
    collect 8 closed.ctrl closed.data ++ collect 17 h.ctrl h.data ++
    List.replicate 5 ({} : Raw.Advice) ++ Fuel.toLimit Detach.childId ++
    Fuel.suffix Detach.childId ++ collect 10 t.ctrl t.data ++ collect 6 r.ctrl r.data ++
    [({} : Raw.Advice)] ++ collect 2 u.ctrl u.data ++ Ending.ops
  return (c,tape)

private def failTest {α : Type} (why : String) : IO α :=
  throw (IO.userError ("finite return " ++ why))

def main (args : List String) : IO Unit := do
  let [file] := args | failTest "expected Core"
  let bytes := (← IO.FS.readBinFile file).data.toList
  let some (p,f,s,_,_,g,u,last) := Ending.check bytes | failTest "check"
  let some (c,xs) := recording p f s g | failTest "tape"
  unless xs.length == 167 && last.ticks == 132 && Ending.returned p u do
    failTest "length or result"
  for steps in [132,133,160,1024] do
    let (.returned,d) := Raw.run Raw.machine p ⟨steps,3⟩ c xs | failTest "return"
    unless d.ticks == 132 do failTest "ticks"
  for steps in [:132] do
    let (.abort .steps,_) := Raw.run Raw.machine p ⟨steps,3⟩ c xs | failTest "budget"
  let some (_,early) := Detach.cut p f g 0 | failTest "early"
  if (Ending.release p f early).isSome then failTest "unserved connection"
  for n in [:4] do
    let (.running,d) := Raw.run Raw.machine p Ending.enough c (xs.take (163+n))
      | failTest "premature return"
    let site := [71,74,75,76][n]?.getD 0
    unless d.ticks == 128+n && place Raw.machine d.live.stack == site do failTest "drop order"
    if (Ending.release p f {u with ctrl := {d with ticks := d.ticks+1}}).isSome then
      failTest "changed cursor"
  IO.println "Echo finite return: 167 transitions, 132 ticks, counter then mutex, result 0."
  IO.println "Echo finite return checked 4 budgets and rejected 132 shortages, early poll and 4 edits."
