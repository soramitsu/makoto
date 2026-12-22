import LoanRecognizeRefuse

open Makoto.S1
open Loans.Nested.Borrow.Joint.Combined.Structured
open Nested Nested.Steps Nested.Canonical Nested.Canonical.Recognize
open CoreVC.Native.Verify

deriving instance DecidableEq for Fragment
deriving instance DecidableEq for Shape

private def updateBody (p : Schema.Program) (i : Nat) (op : Schema.StmtKind) :=
  edit p 9 fun f => {f with body := f.body.map fun c => c.modify 3 fun u =>
    match u.kind with
    | .While hd cond inv dec b unroll =>
      {u with kind := .While hd cond inv dec (b.modify i (fun v => {v with kind := op})) unroll}
    | _ => u}

private def edits (p : Schema.Program) : List Schema.Program :=
  [{p with entry := none},
   {p with fns := p.fns.dropLast},
   {p with types := p.types.reverse},
   edit p 9 (fun f => {f with params := [⟨0,.Value⟩,⟨1,.Ref⟩]}),
   edit p 10 (fun f => {f with params := [⟨0,.Value⟩,⟨1,.Ref⟩]}),
   edit p 10 (fun f => {f with ret := .Int .U16}),
   edit p 9 (fun f => {f with test := true}),
   edit p 9 (fun f => {f with isPublic := true}),
   edit p 9 (fun f => {f with contractCases := ["unexpected"]}),
   edit p 10 (fun f => {f with contractCases := ["unexpected"]}),
   edit p 9 (fun f => {f with locals := f.locals.modify 2 fun x => {x with isMutable := false}}),
   edit p 9 (fun f => {f with locals := f.locals.modify 1 fun x => {x with ghost := true}}),
   edit p 9 (fun f => {f with locals := f.locals.modify 4 fun x => {x with ty := .Int .U8}}),
   edit p 9 (fun f => {f with locals := f.locals.dropLast}),
   edit p 9 (fun f => {f with body := none}),
   edit p 9 (fun f => {f with requires := f.ensures}),
   edit p 9 (fun f => {f with ensures := []}),
   edit p 10 (fun f => {f with requires := []}),
   edit p 10 (fun f => {f with ensures := []}),
   edit p 9 (fun f => {f with mayDiverge := true}),
   edit p 9 (fun f => {f with effects := [.Io]}),
   edit p 10 (fun f => {f with effects := [.Alloc]})]

private def equalGuess (p : Schema.Program) : List Schema.Program :=
  [noCall p, movedSite p,
   updateBody p 0 (.Call (some 5) (.Fn 10) [.Value (.Copy 2),.Shared ⟨1,[]⟩] []),
   updateBody p 1 (.Assign ⟨2,[]⟩ (.Copy 2)),
   updateBody p 3 (.Continue 1)]

private def replay (file : String) (expected : Shape) : IO Unit := do
  let raw := (← IO.FS.readBinFile file).data.toList
  let some shape := readBytes raw | throw (IO.userError "rejected a real file")
  unless shape = expected do throw (IO.userError "wrong fragment")
  let some t := parse 256 raw | throw (IO.userError "tree")
  let some p := Schema.decode t | throw (IO.userError "schema")
  let changed := [raw ++ [0],raw.dropLast,raw ++ [32],raw.set 0 91]
  for bs in changed do
    if (readBytes bs).isSome || (checkTree (packBytes bs) t).isSome then
      throw (IO.userError "altered octets")
  for q in edits p do
    if (recognize q).isSome then throw (IO.userError "accepted an edit")
  for q in equalGuess p do
    unless extract q = some shape do throw (IO.userError "different candidate")
    if (recognize q).isSome then throw (IO.userError "accepted a matching candidate alone")
  for q in [noCall p,movedSite p] do
    unless Infer.accepts q shape.term shape.fuel shape.count &&
        signatures q shape.count && !connected q do
      throw (IO.userError "comparison did not isolate the interface")
  IO.println s!"{raw.length} bytes, syntax fuel {shape.fuel}, {shape.count} temporaries."
  IO.println s!"Rejected {changed.length} octet edits, {(edits p).length} Core edits, {(equalGuess p).length} unchanged candidates."

private def nest : Nat → Fragment
  | 0 => .innerLoop
  | i+1 => .choose (.seq .skip .dispatch) (nest i)

def main (args : List String) : IO Unit := do
  let [firstFile,secondFile] := args | throw (IO.userError "expected two Core files")
  replay firstFile ⟨normal .innerLoop,2⟩
  replay secondFile ⟨normal Release.fragment,3⟩
  let forms : List Fragment := [.skip,.dispatch,.resume,.innerLoop,Samples.every,
    .seq .dispatch (.choose .skip .innerLoop),.choose (.seq .resume .skip) (.choose .skip .dispatch),
    .seq (.seq .dispatch .innerLoop) (.seq .dispatch .skip),calls 64,nest 18]
  for f in forms do
    unless recognize (witness f) = some ⟨normal f,width f⟩ do
      throw (IO.userError "wrong synthetic body")
  IO.println s!"Inferred {forms.length} synthetic bodies."
