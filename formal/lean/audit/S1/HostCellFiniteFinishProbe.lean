import HostCellFiniteRetryBytes

/-! Repeat the raw run with a single allowance set before entry.
    Feed the control machine only advice recovered from this execution. -/
open Makoto.S1 Raw Full Goal HostLive StaticFlow CellStep Mutex Accept
open Mutex.Accept.Finite HostReserve.VC.Package.Echo.Parent
set_option autoImplicit false
set_option maxRecDepth 8192

private def follow (p : Schema.Program) (f : Schema.Func) (b : Raw.Budget) :
    Nat → Start → Option (List Raw.Advice)
  | 0,_ => some []
  | n+1,q => do
    let .ok d := effectAt Raw.machine (generic grant) p f q.data q.ctrl.live.stack | none
    let e := Raw.step Raw.machine p b d.advice q.ctrl
    let tail ← follow p f b n ⟨e.state,d.data,q.aux⟩
    return d.advice :: tail

def recording (p : Schema.Program) (f : Schema.Func) (s : Chain) (g : Start) (word : Int) :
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
  let u := Detach.resume p g word
  let tape := collect 91 c initial ++ Fuel.group ++ Fuel.group ++
    collect 2 v.ctrl v.data ++ [({} : Raw.Advice)] ++
    collect 8 closed.ctrl closed.data ++ collect 17 h.ctrl h.data ++
    List.replicate 5 ({} : Raw.Advice) ++ Fuel.toLimit Detach.childId ++
    Fuel.suffix Detach.childId ++ collect 10 t.ctrl t.data ++ collect 6 r.ctrl r.data ++
    [({} : Raw.Advice)] ++ collect (if word == 0 then 3 else 2) u.ctrl u.data
  return (c,tape)

private def failTest {α : Type} (why : String) : IO α :=
  throw (IO.userError ("finite return " ++ why))

def main (args : List String) : IO Unit := do
  let [file] := args | failTest "expected Core"
  let bytes := (← IO.FS.readBinFile file).data.toList
  let some (p,f,s,_,_,g,u,last) := Ending.check bytes | failTest "check"
  let some (c,pre) := recording p f s g 1 | failTest "tape"
  let xs := pre ++ Ending.ops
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
  let some (p,f,s,_,_,g,a,v,q,last) := Park.Recheck.check bytes | failTest "repeated load"
  let some (c,pre) := recording p f s g 0 | failTest "early tape"
  let b := Park.Recheck.limit
  let some retry := follow p f b 6 (Park.resume p b a) | failTest "resumed path"
  let some compare := follow p f b 2 (Park.Recheck.loaded p v) | failTest "repeated comparison"
  let xs := pre ++ [{switches := true}] ++ retry ++ [({} : Raw.Advice)] ++ compare ++ Ending.ops
  unless pre.length == 164 && xs.length == 178 && last.ticks == 138 && Ending.returned p q do
    failTest "second length or result"
  for steps in [138,139,160,1024] do
    let (.returned,d) := Raw.run Raw.machine p ⟨steps,3⟩ c xs | failTest "second return"
    unless d.ticks == 138 do failTest "second ticks"
  for steps in [:138] do
    let (.abort .steps,_) := Raw.run Raw.machine p ⟨steps,3⟩ c xs | failTest "second budget"
  for (n,site,tick) in [(164,72,128),(165,73,129),(171,68,131),(172,69,132),(174,71,134)] do
    let (_,d) := Raw.run Raw.machine p b c (xs.take n)
    unless d.ticks == tick && place Raw.machine d.live.stack == site do failTest "retry cursor"
  if (Park.Recheck.retry p f u).isSome then failTest "late result used as an early poll"
  if (Ending.releaseAt b p f a).isSome then failTest "release before second poll"
  IO.println "Echo replayed park and the second poll through return in 178 transitions, 138 ticks."
  IO.println "Echo retry checked 4 budgets, 138 shortages, 5 cursors and 2 wrong continuations."
