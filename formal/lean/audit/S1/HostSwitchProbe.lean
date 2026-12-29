import HostFlowSequence
import HostPrefixWindow
import HostReadyInputs

open Makoto.S1 Schema Raw Full Goal HostLive HostLive.Samples StaticFlow
set_option autoImplicit false
set_option maxRecDepth 8192

private def observe : Machine.Obs := fun _ _ => List.replicate 96 31

private def tape (first last : Int) : Machine.Tape observe := fun i a =>
  let r : Host.Reply := ⟨if i = 0 then first else last,List.replicate 96 31⟩
  if h : Host.Admitted observe a.call a.initial r then ⟨r,h⟩
  else Host.fallback observe a.call a.initial


def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected Crypto"
  let p ← program path
  let some f := p.fns[7]? | failCase "missing wrapper"
  let some [call,ret] := f.body | failCase "missing body"
  let decl := fun (i : Nat) (t : Schema.Ty) => LocalDecl.mk (.Temp i) t false false ret.span
  let locals := f.locals ++ [decl 1 .Bool,decl 2 (.Array (.Int .U8) 1),
    decl 3 (.Int .Usize),decl 4 (.Int .Usize),decl 5 (.Option (.Int .I64)),decl 6 (.Int .I64)]
  let byte := Operand.Const (.Int "7" .U8)
  let idx := fun i => Operand.Const (.Int i .Usize)
  let atSite := fun site k => Stmt.mk k site ret.span
  let test := atSite 1 (.Let 5 (.Binary .Lt (.Copy 4) (.Const (.Int "0" .I64))))
  let check := fun lo hi => atSite 4 (.RangeCheck ⟨6,[]⟩ (idx lo) (idx hi) 7 8)
  let mk := fun lo hi (binder : Nat) (exhaustive : Bool) =>
    let hit := [atSite 6 (.Let 6 (.Array [byte])),check lo hi,atSite 7 (.Return (some (.Copy 10)))]
    let arms : List SwitchArm := [⟨.Some (some binder),hit⟩] ++ (if exhaustive then [⟨.None,[]⟩] else [])
    let yes := [atSite 3 (.Let 9 (.Some (.Copy 4)))]
    let no := [atSite 8 (.Let 9 .None)]
    let code := [call,test,atSite 2 (.If (.Copy 5) yes no),atSite 5 (.Switch (.Copy 9) arms),
      atSite 9 call.kind,atSite 10 ret.kind]
    {p with fns := p.fns.set 7 {f with body := some code, locals, ensures := []}}
  let q := mk "0" "1" 10 true
  let some g := q.fns[7]? | failCase "missing test"
  let some (body,rows) := Sequence.questions q 7 |
    failCase s!"static {selection q [7]} gen {(HostQuestions.walk q g none).isSome}"
  unless Sequence.ticks min body == 7 && Sequence.ticks max body == 8 &&
      rows.length == 2 && Sequence.verify q 7 WindowRows.prefixLayout do failCase "switch certificate"
  for other in [mk "0" "1" 8 true,mk "0" "1" 10 false] do
    if (Sequence.questions other 7).isSome then failCase "case or binder"
  for other in [mk "1" "0" 10 true,mk "0" "2" 10 true] do
    let some (_,changed) := Sequence.questions other 7 | failCase "generation"
    if changed.length != 2 || Sequence.verify other 7 WindowRows.prefixLayout then failCase "wrong range"
  let before : Host.Bytes := List.replicate 97 7
  let values := HostPrefix.values [8] [1,2,3,4] [9] before
  let some s := Calls.prepare q g values | failCase "preparation"
  let some c := Raw.beginAt machine q 7 | failCase "entry"
  for first in [-4095,-1,96] do
    for last in [-4095,-1,96] do
      let run := fun (steps fuel : Nat) =>
        let b : Raw.Budget := ⟨steps,1⟩
        drive machine (Machine.engine observe) q g b fuel c
          ⟨Calls.boot g 7 s b,Effects.World.finite [],tape first last⟩
      let len := if first < 0 then 8 else 7
      let z := if first < 0 then first else last
      for steps in [len,8] do
        let .success out := run steps 84 | failCase "execution"
        unless out.state.ticks == len && out.value == number z .I64 do failCase "reply"
      for (steps,fuel) in [(len-1,84),(8,len-1)] do
        let .rejected .limit _ _ := run steps fuel | failCase "limit"
  IO.println "option switch, 2 questions, 7 to 8 ticks, 18 returns, 18 limits, 4 refusals"
