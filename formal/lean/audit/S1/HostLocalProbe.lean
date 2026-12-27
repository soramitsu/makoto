import HostFlowSequence
import HostPrefixWindow
import HostReadyInputs

open Makoto.S1 Schema Raw Full Goal HostLive HostLive.Samples StaticFlow
set_option autoImplicit false
set_option maxRecDepth 8192

private def observe : Machine.Obs := fun _ _ => List.replicate 96 31

private def tape (n : Nat) (status : Int) : Machine.Tape observe := fun i a =>
  let r : Host.Reply := ⟨if i+1 = n then status else -2,List.replicate 96 31⟩
  if h : Host.Admitted observe a.call a.initial r then ⟨r,h⟩
  else Host.fallback observe a.call a.initial


def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected Crypto"
  let p ← program path
  let some f := p.fns[7]? | failCase "missing wrapper"
  let some [call,ret] := f.body | failCase "missing body"
  let decl := fun (i : Nat) (t : Schema.Ty) => LocalDecl.mk (.Temp i) t false (i == 1) ret.span
  let locals := f.locals ++ [decl 1 (.Int .I64),decl 2 (.Array (.Int .U8) 1),
    decl 3 (.Int .Usize),decl 4 (.Option (.Int .U8))]
  let byte := Operand.Const (.Int "7" .U8)
  let idx := fun i => Operand.Const (.Int i .Usize)
  let claim := fun b => StmtKind.Ghost (.Assert ⟨.Bool b,.Bool,ret.span⟩ .Auto)
  let mixed : List StmtKind := [call.kind,.Let 5 (.Use (.Copy 4)),
    .Assign ⟨5,[]⟩ (.Const (.Int "0" .I64)),claim true,
    .Let 6 (.Array [byte]),.BoundsCheck 7 (idx "0") ⟨6,[]⟩,
    .Let 8 (.Some byte),.VariantCheck ⟨8,[]⟩ 1,call.kind,ret.kind]
  let mk := fun (ks : List StmtKind) =>
    let code := ks.zipIdx.map fun (k,n) => Stmt.mk k n ret.span
    {p with fns := p.fns.set 7 {f with body := some code, locals, ensures := f.ensures.take 1}}
  let q := mk mixed
  let layout := {WindowRows.prefixLayout with
    status := WindowRows.signed 14,
    result := WindowRows.signed 18}
  let some (_,gs) := Sequence.questions q 7 | failCase "mixed questions"
  unless gs.length == 4 && Sequence.verify q 7 layout do failCase "mixed proof"
  let some g := q.fns[7]? | failCase "test body"
  for bad in [mixed.set 3 (claim false),mixed.set 5 (.BoundsCheck 7 (idx "1") ⟨6,[]⟩),
      mixed.set 7 (.VariantCheck ⟨8,[]⟩ 0)] do
    let some (_,changed) := Sequence.questions (mk bad) 7 | failCase "no changed questions"
    if changed.length != 4 || Sequence.verify (mk bad) 7 layout then
      failCase "false assertion, bounds or variant"
  for bad in [mixed.set 9 (.Return (some (.Move 4))),mixed.set 3 (.Drop ⟨5,[]⟩),mixed.set 2 (.Assign ⟨0,[]⟩ (.Copy 4))] do
    if (Sequence.questions (mk bad) 7).isSome then failCase "illegal local write or drop"
  let some temp := locals[7]? | failCase "index"
  let changedIndex := {g with locals := locals.set 7 {temp with isMutable := true}}
  if (Sequence.questions {q with fns := q.fns.set 7 changedIndex} 7).isSome then
    failCase "mutable bound destination"
  let before : Host.Bytes := List.replicate 97 7
  let values := HostPrefix.values [8] [1,2,3,4] [9] before
  for (arg,ty) in [(some (.Copy 4 : Schema.Operand),Schema.Ty.Int .I64),(some (.Copy 6),.Array (.Int .U8) 1),
      (some (.Const (.Int "0" .I64)),.Int .I64),(none,.Unit)] do
    let code := (mixed.set 9 (.Return arg)).zipIdx.map fun (k,n) => Stmt.mk k n ret.span
    let test := {g with body := some code, ret := ty, ensures := if arg.isNone ||
        (match arg with | some (.Const _) | some (.Copy 6) => true | _ => false) then [] else g.ensures}
    let r := {q with fns := q.fns.set 7 test}
    let typ := match arg with
      | none => "unit"
      | some (.Const _) => "constant"
      | some (.Copy _) => "copy"
      | _ => "move"
    unless Sequence.verify r 7 layout do
      failCase s!"{typ} static {selection r [7]} seq {(Sequence.questions r 7).isSome}"
    let some s := Calls.prepare r test values | failCase "preparation"
    let some c := Raw.beginAt machine r 7 | failCase "entry"
    for z in [96,-4095] do
      let run := fun (steps fuel : Nat) =>
        let b : Raw.Budget := ⟨steps,1⟩
        drive machine (Machine.engine observe) r test b fuel c
          ⟨Calls.boot test 7 s b,Effects.World.finite [],tape 2 z⟩
      let .success out := run 10 104 | failCase "execution"
      let expected := match arg with
        | none => Full.unit
        | some (.Const _) => number 0 .I64
        | some (.Copy 6) => encode [7]
        | _ => number z .I64
      unless out.state.ticks == 10 && out.value == expected do failCase "wrong return"
      for (steps,fuel) in [(0,104),(9,104),(10,0),(10,9)] do
        let .rejected .limit _ _ := run steps fuel | failCase "limit"
  IO.println "mixed host calls, 4 rows, 8 returns, 32 limits, 3 false claims and 4 static refusals"
