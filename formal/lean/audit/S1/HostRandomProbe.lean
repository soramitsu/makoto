import HostRandomModel
import DataBytes

/-! Check the decoded Gate initialization and first call using precisely
    the static premise of RandomReady.firstCall. Exercise the independent
    dispatcher on the resulting store, a repeat, and variant fixtures. -/
open Makoto.S1 Schema Raw Full HostLive HostLive.RandomReady
set_option autoImplicit false

private def failCase {α : Type} (msg : String) : IO α := throw (IO.userError msg)

private def variant (count : Schema.Operand) : StmtKind :=
  .Call (some 1) (.Fn 9) [.Mut ⟨0,[]⟩,.Value count] []

private def constant (s : String) : StmtKind := variant (.Const (.Int s .Usize))

private def exact (p : Schema.Program) (f : Func) (k : StmtKind) (s : Store)
    (bs : Host.Bytes) (count : Int) : Bool :=
  match prepare p f s k with
  | some ⟨.Random,1,9,[.buffer 0 xs,.scalar .Usize z],some 0,ys⟩ =>
    xs == bs && ys == bs && z == count
  | _ => false

def main (args : List String) : IO Unit := do
  let [path] := args | failCase "expected gate.json"
  let bytes := (← IO.FS.readBinFile path).data.toList
  let some tree := Raw.jsonAt (bytes.length+1) bytes | failCase "Core JSON"
  unless Windows.CoreBytes.encode (bytes.length+1) tree == some (packQuick bytes) do
    failCase "noncanonical Core"
  let some p := Schema.decode tree | failCase "Core"
  let some f := p.fns[5]? | failCase "draw"
  let some g := p.fns[9]? | failCase "os_random"
  unless p.package == "gate" && f.name.modName == "main" && f.name.name == "draw" do
    failCase "unexpected declaration"
  let some (init::loop::_) := f.body | failCase "draw body"
  let .Let 0 (.Repeat (.Const (.Int "0" .U8)) 1) := init.kind | failCase "initial byte"
  let .While [] (.Const (.Bool true)) [] [] (call::_) false := loop.kind | failCase "loop"
  let .Call (some 1) (.Fn 9) [.Mut ⟨0,[]⟩,.Value (.Const (.Int "1" .Usize))] [] := call.kind |
    failCase "draw call"
  let k := call.kind
  unless init.site == 0 && loop.site == 1 && call.site == 2 && start p f 1 k do
    failCase "static setup and call"
  let some st := Static.atomic p f (Static.begin f) init.kind | failCase "static init"
  let post := afterCall st k
  unless check p f post k && post.ready ⟨0,[]⟩ && post.ready ⟨1,[]⟩ &&
      !post.may 0 && !post.may 1 && post.whole.length == st.whole.length &&
      post.maybe.length == st.maybe.length && decide (afterCall post k = post) do
    failCase "updated static model"
  let varied : Static.St := {st with
    holes := [(⟨0,[]⟩,true),(⟨1,[]⟩,true),(⟨2,[]⟩,false)]
    facts := [(⟨6,[]⟩,0)]
    index := [(.Range 5 6,⟨0,[]⟩,none)]}
  let marked := afterCall varied k
  unless decide (marked.holes = [(⟨2,[]⟩,false)]) && decide (marked.facts = varied.facts) &&
      decide (marked.index = varied.index) && marked.ready ⟨0,[]⟩ && marked.ready ⟨1,[]⟩ do
    failCase "post places"
  let some before := Full.init p f [] | failCase "frame"
  let .ok after := Full.perform f before init.kind | failCase "execute init"
  let s := after.data
  unless typed p f s && ticketSafe k s && exact p f k s [0] 1 do failCase "actual store"

  -- The same checked operation may overwrite an old result temporary.
  let w := Effects.World.finite []
  let noInputs : Host.Observe HostLive.Inputs := fun _ _ => []
  let some (again,_) := HostLive.step p f k noInputs s w ⟨-1,[17]⟩ | failCase "error reply"
  unless ticketSafe k again && exact p f k again [17] 1 do failCase "repeat"

  -- Mutations use the original declarations. A copy becomes readable
  -- after a matching statically checked initialization of count slot 5.
  let put := StmtKind.Let 5 (.Use (.Const (.Int "1" .Usize)))
  let some u := Static.atomic p f st put | failCase "count type"
  let .ok got := Full.perform f s put | failCase "count store"
  let copy := variant (.Copy 5)
  unless check p f u copy && exact p f copy got.data [0] 1 do failCase "copied count"
  let some buf := f.locals[0]? | failCase "buffer"
  let some dst := f.locals[1]? | failCase "destination"
  let slice := {f with locals := f.locals.set 0 {buf with ty := .Slice (.Int .U8)}}
  unless check p slice st k && exact p slice k s [0] 1 do failCase "slice shape"
  let tooMany := constant "2"
  unless check p f st tooMany && exact p f tooMany s [0] 2 &&
      (HostLive.step p f tooMany noInputs s w ⟨-1,[]⟩).isSome do failCase "oversize error"

  let mut staticChecks := 0
  let mut runtimeChecks := 0
  for bad in [copy,variant (.Move 5),variant (.Copy 0),variant (.Copy 1),
      variant (.Const (.Int "1" .U8)),constant "01",constant "-1",
      constant "18446744073709551616",constant "x",
      .Call (some 1) (.Fn 9) [.Shared ⟨0,[]⟩,.Value (.Const (.Int "1" .Usize))] [],
      .Call (some 1) (.Fn 9) [.Mut ⟨0,[.Index 5]⟩,.Value (.Const (.Int "1" .Usize))] [],
      .Call (some 0) (.Fn 9) [.Mut ⟨0,[]⟩,.Value (.Const (.Int "1" .Usize))] []] do
    if check p f st bad || (prepare p f s bad).isSome then failCase "changed argument accepted"
    staticChecks := staticChecks + 1
    runtimeChecks := runtimeChecks + 1
  for bad in [{f with effects := []},
      {f with locals := f.locals.set 0 {buf with ghost := true}},
      {f with locals := f.locals.set 0 {buf with isMutable := false}},
      {f with locals := f.locals.set 0 {buf with ty := .Array (.Int .U8) (2^64)}},
      {f with locals := f.locals.set 1 {dst with ty := .Int .Usize}},
      {f with locals := f.locals.set 1 {dst with isMutable := true}}] do
    if check p bad st k || (prepare p bad s k).isSome then failCase "changed caller accepted"
    staticChecks := staticChecks + 1
    runtimeChecks := runtimeChecks + 1
  for bad in [{g with body := some []},{g with effects := []},{g with ret := .Int .Usize}] do
    let q := {p with fns := p.fns.set 9 bad}
    if check q f st k || (prepare q f s k).isSome then failCase "changed signature accepted"
    staticChecks := staticChecks + 1
    runtimeChecks := runtimeChecks + 1
  if check p f (Static.begin f) k || (prepare p f before k).isSome then
    failCase "uninitialized buffer accepted"
  staticChecks := staticChecks + 1
  runtimeChecks := runtimeChecks + 1
  for slot in [0,1] do
    let stale := {s with tickets := [Data.Ticket.mk 0 [] slot 1 0]}
    if ticketSafe k stale || (prepare p f stale k).isSome then failCase "stale ticket accepted"
    runtimeChecks := runtimeChecks + 1
  if (HostLive.step p f tooMany noInputs s w ⟨0,[1,2]⟩).isSome then
    failCase "oversize success accepted"
  runtimeChecks := runtimeChecks + 1
  IO.println s!"gate draw s2 prepared, repeat, copy, slice, oversize error, {staticChecks} static and {runtimeChecks} runtime rejections"
