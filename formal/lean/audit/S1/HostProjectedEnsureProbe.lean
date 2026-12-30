import HostProjectedEnsurePackage

/-! Exercise actual printed precondition and postcondition duties,
    both exclusive versions, integer range binders and old reads.
    Also run the compiled bodies under two different budgets. -/
open Makoto.S1 Schema Raw Full HostReserve.Projected
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α := throw (IO.userError msg)

private def check (dir : System.FilePath) (name : String) (route : WindowsContracts.Route)
    (i count : Nat) (edits : List (String × String)) : IO Schema.Program := do
  let core := (← IO.FS.readBinFile (dir / (name ++ ".json"))).data.toList
  let observer ← IO.FS.readBinFile (dir / (name ++ ".ukehi"))
  let some text := String.fromUTF8? observer | bad "observer text"
  let some (p,f,gs) := Ensure.verify core observer.data.toList route i | bad name
  unless gs.length == count && !f.ensures.isEmpty &&
      gs.all (fun g => g.closed p && decide (g.cls = .specWf) && g.site.isNone) do bad "rows"
  for (before,after) in edits do
    let changed := text.replace before after
    if changed == text || (Ensure.verify core changed.toUTF8.data.toList route i).isSome then
      bad s!"{name} edit {before}"
  if (Ensure.verify core.dropLast observer.data.toList route i).isSome then bad "truncated"
  let some first := f.ensures.head? | bad "postcondition"
  let zero : Spec := ⟨.Int "0",.MathInt,first.span⟩
  let quotient : Spec := ⟨.Binary .Div zero zero,.MathInt,first.span⟩
  let changed := {f with ensures := [{first with prop :=
    ⟨.Binary .Eq quotient zero,.Bool,first.span⟩}]}
  if (Goal.contract p changed).isNone || (Ensure.emit p changed).isSome then
    bad "unsupported division"
  if name == "pair" then
    let some source := String.fromUTF8? ⟨core.toArray⟩ | bad "Core text"
    let altered := source.replace "\"Machine\":[\"SubWrap\"" "\"Machine\":[\"AddWrap\""
    let edited := altered.toUTF8.data.toList
    let some q := Raw.decodeAll edited | bad "edited Core"
    let some g := q.fns[i]? | bad "edited declaration"
    let some same := Ensure.emit q g | bad "edited segment"
    if source == altered || same.map Duty.stamp != gs.map Duty.stamp ||
        (Ensure.verify edited observer.data.toList route i).isSome then bad "changed postcondition"
  return p

private def obs : HostBox.Obs := fun _ _ => []

private def run (p : Schema.Program) (fid : Nat) (args : List Full.Value)
    (value : Full.Value) (slots : List Full.Value) : IO Unit := do
  let req : HostBox.Request obs :=
    ⟨fid,args,⟨1024,64⟩,1024,fun _ => true,17,(fun _ a => Host.fallback obs a.call a.initial),
      Effects.World.finite [],Calls.noInput⟩
  let .rejected .limit _ _ := HostReserve.enter p {req with fuel := 0} | bad "short fuel"
  let .success out := HostReserve.enter p req | bad "run"
  let after := out.memory.host.calls.live.store.locals.take slots.length
  unless out.value == value && after == slots do bad s!"{p.package} returned slots"

private def list (t : IntTy) (xs : List Int) := Full.Value.node .array (xs.map (number · t))

def main (args : List String) : IO Unit := do
  let [root] := args | bad "input directory"
  let pair ← check root "pair" (.arrays Goal.PairRows.rows) 5 4
    [("(lt i0 (Makoto.Seq.len v6))","(lt i0 (Makoto.Seq.len v1))"),
     ("(eq (Makoto.Seq.get v5 i0) v2)","(eq (Makoto.Seq.get v5 i0) v3)"),
     ("(eq (Makoto.Seq.len v5) (Makoto.Seq.len v0))","(eq (Makoto.Seq.len v5) (Makoto.Seq.len v1))")]
  let left := list .U8 [0,0,0,0]
  let right := list .U8 [0,0,0]
  run pair 5 [left,right,number 23 .U8,number 7 .U8] (number 16 .U8)
    [list .U8 [23,0,0,0],list .U8 [7,0,0]]
  run pair 5 [left,right,number 0 .U8,number 1 .U8] (number 255 .U8)
    [list .U8 [0,0,0,0],list .U8 [1,0,0]]
  let fill ← check root "fill" (.arrays Goal.ArrayRecipe.Fill.rows) 9 3
    [("b3_i:Int","b4_i:Int"),("(lt v5 v2)","(le v5 v2)"),
      ("(lt v5 (Makoto.Seq.len v0))","(lt v5 (Makoto.Seq.len v4))")]
  run fill 9 [list .U32 [3,4,5,6],number 1 .Usize,number 3 .Usize,number 17 .U32] unit
    [list .U32 [3,17,17,6]]
  let _ ← check root "crypto" .crypto 7 4
    [("(gt (Makoto.Seq.len v5) i96)","(ge (Makoto.Seq.len v5) i96)"),
      ("(lt i96 (Makoto.Seq.len v3))","(lt i96 (Makoto.Seq.len v5))")]
  let dir : System.FilePath := root
  let core := (← IO.FS.readBinFile (dir / "echo.json")).data.toList
  let doc := (← IO.FS.readBinFile (dir / "echo.ukehi")).data.toList
  let some (echo,_,[_,_]) := Ensure.observe core doc .parent 6 | bad "Echo shift"
  let some frame := echo.fns[20]? | bad "Echo frame declaration"
  let some [_,_] := Ensure.questions echo 20 frame | bad "Echo frame"
  IO.println "Matched four Echo declaration duties on the parent route."
  IO.println "Matched 11 declaration duties for pair, fill and crypto. Checked three returns and three fuel limits."
  IO.println "Rejected a changed result clause, eight printed edits, three truncated cores and unsupported division."
