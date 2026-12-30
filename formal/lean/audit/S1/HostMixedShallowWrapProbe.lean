import HostMixedShallowWrapReady

/-! Compare depth two with the reference depth three, for both
    allocator answers and two different allocation cursors. Stop at
    the raw option, before any branch attempts to consume it. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (root)
open Constructor.Entry.Dispatch.Rules.Levels Coverage
open Coverage.Transcript.Startup
open Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo shallow wrapper " ++ msg))

private def obs : Machine.Obs := fun _ _ => [37]
private def envTape (left right : Host.Reply) (fd : Int) : Machine.Tape obs := fun n site =>
  let r : Host.Reply := if n == 0 then left else if n == 1 then right else ⟨fd,[]⟩
  if ok : Host.Admitted obs site.call site.initial r then ⟨r,ok⟩
  else Host.fallback obs site.call site.initial

open Reader.Limit.Decision

private def skipped : List Host.Reply :=
  [⟨-4095,List.replicate 8 255⟩,⟨0,List.replicate 8 0⟩,⟨6,List.replicate 8 53⟩,
   ⟨9223372036854775807,List.replicate 8 54⟩]

private def inspect (p : Schema.Program) (req : HostBox.Request obs) (a : Node obs)
    (n : Nat) (grant : Bool) : IO Unit := do
  let high := Shallow.tall req
  let .handoff b := Entry.Dispatch.start p high | bad "reference handoff"
  let some j := Constructor.make p req.budget a | bad "constructor"
  let some k := Constructor.make p high.budget b | bad "reference constructor"
  let u := Constructor.registered p req.budget a j 1
  let v := Constructor.registered p high.budget b k 1
  unless u.ctrl.ticks == v.ctrl.ticks && u.data.host.calls.room == 1 &&
      v.data.host.calls.room == 2 && u.data.next == req.next && v.data.next == req.next &&
      (CellStep.store u).locals == (CellStep.store v).locals do bad "registration"
  let small := Constructor.wrapper p req.budget u
  let tall := Constructor.wrapper p high.budget v
  let result := FirstWrap.resume p req a j
  let some (.live 10 t) := result.tasks.read 1 | bad "resumed task"
  let some ⟨.mutex,2,value⟩ := result.cells.read 1 | bad "resident mutex"
  unless value == EchoLock.stats 0 0 && t.data.host.calls.room == 1 &&
      t.data.stock == a.data.stock && t.data.host.world.history.length == 3 do
    bad "resumed frame"
  if n == 1 then
    unless small.isNone && tall.isNone && t.ctrl.ticks == a.ctrl.ticks+1 &&
        t.data.next == req.next && (t.aux 9).isNone do bad "unfunded turn"
    let some (.mutex 1) := t.aux 8 | bad "raw handle"
  else
    let some x := small | bad "wrapper"
    let some y := tall | bad "reference wrapper"
    for w in [x,y] do
      unless w.site.fid == 34 && w.site.pos == 13 && w.site.dst == 9 && w.src == 8 &&
          w.cell.id == 1 && w.cell.tag == 2 do bad "decoded wrapper"
    let expected := Shallow.Wrap.lowerNode (Constructor.result p high.budget v y req.oracle)
    unless t.ctrl.ticks == a.ctrl.ticks+2 && t.ctrl.ticks == expected.ctrl.ticks &&
        (CellStep.store t).locals == (CellStep.store expected).locals &&
        t.data.host.calls.room == expected.data.host.calls.room &&
        t.data.next == req.next+1 && t.data.next == expected.data.next &&
        (t.aux 8).isNone && (expected.aux 8).isNone do bad "paid turn"
    for z in [t,expected] do
      match z.aux 9 with
      | some (.optional none) => if grant then bad "refused grant"
      | some (.optional (some (.shared (.mutex 1)))) => unless grant do bad "granted refusal"
      | _ => bad "optional handle"

def main (files : List String) : IO Unit := do
  let [file] := files.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := EchoLock.decode bs | bad "decode"
  unless Receipts.Listener.onProgram p && Shallow.Wrap.checked p do bad "source guard"
  let some f := p.fns[10]? | bad "main"
  let some (stmt :: rest) := f.body | bad "body"
  let some wrap := p.fns[34]? | bad "declaration"
  let source := stmt :: rest
  for (i,fn) in [(10,{f with body := some (source.set 10 stmt)}),
      (34,{wrap with body := some []})] do
    if Shallow.Wrap.checked {p with fns := p.fns.set i fn} then bad "changed wrapper"
  let mut cuts := 0
  let mut granted := 0
  let mut refused := 0
  for (left,right) in skipped.zip skipped.reverse do
    for cursor in [0,23] do
      for grant in [false,true] do
        let oracle := fun i => if i == cursor then grant else !grant
        let tape := envTape left right (if cursor == 0 then 1 else 9223372036854775807)
        let start := {root with budget := ⟨1024,2⟩,fuel := 512,next := cursor}
        let .handoff first := Entry.Dispatch.start p (HostReserve.VC.actual start oracle tape) |
          bad "initial handoff"
        for n in [1,2,7] do
          let input := {start with budget := ⟨first.ctrl.ticks+n,2⟩}
          let req := HostReserve.VC.actual input oracle tape
          let .handoff a := Entry.Dispatch.start p req | bad "actual handoff"
          inspect p req a n grant
          if n == 1 then cuts := cuts+1
          else if grant then granted := granted+1
          else refused := refused+1
  unless (cuts,granted,refused) == (16,16,16) do bad "counts"
  IO.println "Echo depth two wrapper 16 unfunded turns, 16 grants and 16 refusals. Checked lower call room and two allocation cursors. Rejected 2 source changes."
