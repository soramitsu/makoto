import DataCallMixedLiterals
import DataSubsetCert

/-! Check the real ranged print_bytes site in crypto::sign. Also check
    exact runtime window selection and malformed evidence in isolation. -/
open Makoto.S1 Schema Raw Full Goal Calls Calls.Separation Local.Pre.StoreView
set_option autoImplicit false

private def failed {α : Type} (why : String) : IO α := throw (IO.userError why)

private def runtime : IO Unit := do
  let q : Place := ⟨0,[.Range 1 2]⟩
  let sample : List Nat := [9,0,255,1]
  let make := fun (lo hi : Nat) => ({
    locals := [Constant.value sample,number lo .Usize,number hi .Usize]
    tickets := [⟨0,[],1,4,lo⟩,⟨0,[],2,4,hi⟩] } : Store)
  let s := make 1 3
  unless Output.event s (.bytes ⟨0,[]⟩) == some (.inl sample) &&
      Output.event s (.bytes q) == some (.inl [0,255]) &&
      Output.event (make 4 4) (.bytes q) == some (.inl []) do failed "wrong window"
  for bad in [make 2 1,make 0 5,{s with tickets := s.tickets.tail},
      {s with tickets := s.tickets.take 1},{s with locals := s.locals.set 1 (number 0 .Usize)},
      {s with locals := s.locals.set 0 (Constant.value [9,0,256,1])}] do
    if (Output.event bad (.bytes q)).isSome then failed "invalid runtime window"

private def checkSite (p : Program) (f : Func) (st : Static.St) (x : Stmt) : IO Unit := do
  let .Call dst (.Fn i) args ghosts := x.kind | failed "console"
  let some (.bytes q) := printSite p dst i args ghosts | failed "print_bytes"
  let some d := f.locals[6]? | failed "root"
  let some lo := f.locals[10]? | failed "endpoint"
  let some out := Calls.stmt Mixed.rule p f x st | failed "rejected checked range"
  unless q == ⟨6,[.Range 10 11]⟩ && out.next == some st &&
      readyOutput f st (.bytes ⟨6,[]⟩) do failed "changed state"
  let root := fun (e : LocalDecl) => {f with locals := f.locals.set 6 e}
  let slice := root {d with ty := .Slice (.Int .U8)}
  let ticket := fun (n : Option Nat) => {st with index := [(.Range 10 11,⟨6,[]⟩,n)]}
  unless readyOutput slice st (.bytes ⟨6,[]⟩) && readyOutput slice (ticket none) (.bytes q)
    do failed "slice"
  for bad in [{f with effects := []},root {d with ghost := true},root {d with ty := .Array .Bool 97},
      root {d with ty := .Array (.Int .U8) (2^64)},
      {f with locals := f.locals.set 10 {lo with ty := .Int .I64}}] do
    if (Calls.stmt Mixed.rule p bad x st).isSome then failed "changed declaration"
  for bad in [{st with index := []},ticket none,ticket (some 96),
      {st with index := [(.Range 11 10,⟨6,[]⟩,some 97)]},
      {st with index := [(.Range 10 11,⟨5,[]⟩,some 97)]},
      {st with holes := [(⟨6,[]⟩,true)]},{st with whole := st.whole.set 6 false}] do
    if (Calls.stmt Mixed.rule p f x bad).isSome then failed "changed static state"

def main (paths : List String) : IO Unit := do
  let some file := paths.find? (fun s => s.endsWith "crypto.json") | failed "missing package"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := Subset.readCore bs | failed "canonical Core"
  let some f := p.fns[6]? | failed "caller"
  let some code := f.body | failed "body"
  unless p.package == "crypto" && Calls.function Mixed.rule p f && !Calls.accepts Mixed.rule p
    do failed "function or package verdict"
  runtime
  let mut st := Static.begin f
  for x in code do
    if x.site == 18 then
      checkSite p f st x
      IO.println "Checked crypto::sign including ranged byte output at site 18. Package still refused."
      IO.println "Rejected 12 static edits and 6 malformed runtime views."
      return
    let some out := Calls.stmt Mixed.rule p f x st | failed s!"refused site {x.site}"
    let some next := out.next | failed "early exit"
    st := next
  failed "missing print"
