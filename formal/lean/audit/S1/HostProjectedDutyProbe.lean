import HostProjectedDutyLive
import HostProjectedDutyPair
import HeapRecords

/-! Check two precondition reads in the original pair release and a
    dynamic selection in both the caller and the callee. The call
    obligations alone permit reordering the two contract clauses. -/
open Makoto.S1 Schema Raw Full HostReserve.Projected
open Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α := throw (IO.userError msg)

private def release (dir : System.FilePath) : IO Unit := do
  let core := (← IO.FS.readBinFile (dir / "pair.json")).data.toList
  let observer ← IO.FS.readBinFile (dir / "pair.ukehi")
  let route := Coverage.Transcript.Route.ordinary (.arrays Goal.PairRows.rows)
  let some (p,f,[left,right]) := Duty.observe core observer.data.toList route 5 | bad "pair"
  unless f.name.name == "difference" && f.requires.length == 2 &&
      decide (left.cls = .specWf ∧ right.cls = .specWf) &&
      left.closed p && right.closed p && left.binders.length == 4 &&
      left.hyps.length == 5 && right.hyps.length == 6 &&
      left.hyps == right.hyps.take 5 && left.claim != right.claim do bad "published reads"
  let some text := String.fromUTF8? observer | bad "observer text"
  for (fromText,toText) in [("(lt i0 (Makoto.Seq.len v0))","(lt i0 (Makoto.Seq.len v1))"),
      ("(eq (Makoto.Seq.get v0 i0) i0)","(eq (Makoto.Seq.get v0 i0) i1)"),
      ("#d.spec_wf.1","#d.spec_wf.2")] do
    let altered := text.replace fromText toText
    if altered == text || (Duty.observe core altered.toUTF8.data.toList route 5).isSome then
      bad s!"observer edit {fromText}"
  if (Duty.observe core.dropLast observer.data.toList route 5).isSome then bad "core truncation"

private def sp : Schema.Span := ⟨0,0,0⟩
private def word : Schema.Ty := .Int .I64
private def row : Schema.Ty := .Vec word
private def rows : Schema.Ty := .Vec row
private def size : Schema.Ty := .Int .Usize
private def arg (i : Nat) : Spec := ⟨.Lift ⟨.Local i,size,sp⟩,.MathInt,sp⟩
private def limit (i : Nat) (xs : Spec) : Clause :=
  ⟨⟨.Binary .Lt (arg i) ⟨.SeqLen xs,.MathInt,sp⟩,.Bool,sp⟩,.Inline,sp⟩

private def task (child reverse : Bool) : Func :=
  let types := [rows,size,size,.Bool,size,rows]
  let locals := types.zipIdx.map fun x => LocalDecl.mk (.Temp x.2) x.1 false (x.2 == 5) sp
  let outer : Spec := ⟨.View ⟨.Local 0,rows,sp⟩,.Seq row,sp⟩
  let inner : Spec := ⟨.View ⟨.SeqIndex outer (arg 1),row,sp⟩,.Seq word,sp⟩
  let guards := [limit 1 outer,limit 2 inner]
  let code : Block := if child then [
    ⟨.BoundsCheck 4 (.Copy 1) ⟨0,[]⟩,0,sp⟩,
    ⟨.Call (some 3) (.Fn 0) [.Mut ⟨0,[.Index 4]⟩,.Value (.Copy 2)] [],1,sp⟩,
    ⟨.Return (some (.Copy 2)),2,sp⟩]
    else [⟨.Let 5 (.Use (.Move 0)),3,sp⟩,
      ⟨.Call (some 4) (.Fn 2) [.Mut ⟨5,[]⟩,.Value (.Copy 1),.Value (.Copy 2)] [],4,sp⟩,
      ⟨.Return (some (.Move 5)),5,sp⟩]
  ⟨⟨"reads",if child then "child" else "caller"⟩,true,false,false,false,[],
    [⟨0,if child then .RefMut else .Value⟩,⟨1,.Value⟩,⟨2,.Value⟩],
    if child then size else rows,locals,if reverse then guards.reverse else guards,[],none,[],
    [.Alloc],some code,none,false,sp⟩

private def packet (caller child : Bool) : IO (List UInt8) := do
  let some op := Heap.Contracts.record word "i64" .VecTryReserve | bad "intrinsic"
  let p : Schema.Program := ⟨"reads",["src/main.mkt"],[],[],[],[],
    [op,task false caller,task true child],[],some 1⟩
  let some (n,w) := Windows.CoreBytes.encode 512 (Schema.encode p) | bad "encode"
  return (List.range n).map fun j => (w >>> (8*j)).toUInt8

private def obs : HostBox.Obs := fun _ _ => []
private def input (r : Nat) (grant : Bool) : HostBox.Request obs :=
  let child := Full.Value.node (.vec (some 2) 2) [number 9 .I64,number 6 .I64]
  let outer := Full.Value.node (.vec (some 1) 3) [child]
  ⟨1,[outer,number 0 .Usize,number 1 .Usize],⟨r,r+1⟩,r,
    fun _ => grant,17,(fun _ a => Host.fallback obs a.call a.initial),
    Effects.World.finite [],Calls.noInput⟩

def main (args : List String) : IO Unit := do
  let [root] := args | bad "input directory"
  release root
  let bs ← packet false false
  let some p := Duty.verify bs 16 32 12 | bad "definedness"
  let some (_,r,_) := Callee.packet bs p 16 32 12 1 | bad "call packet"
  for child in [false,true] do
    let some [g] := Duty.emit p (task child false) | bad "definedness obligations"
    unless decide (g.cls = .specWf) && g.closed p && Duty.accepts 12 [g] &&
      !(Duty.accepts 1 [g]) && !(Duty.accepts 12 [{g with hyps := []}]) do bad "hypotheses"
  for grant in [false,true] do
    let a := input r grant
    let some _ := Callee.qualify bs a 16 32 12 | bad "admission"
    let .success out := HostReserve.Projected.enter p a | bad "run"
    unless out.history.length == r && out.memory.next == 18 &&
        Calls.engine.books out.memory.host.calls == (if grant then [2] else []) do
      bad s!"oracle {grant} {out.memory.next} {Calls.engine.books out.memory.host.calls}"
  for (caller,child) in [(true,false),(false,true),(true,true)] do
    let altered ← packet caller child
    if (Edge.verify altered 16 32 12).isNone || (Duty.verify altered 16 32 12).isSome then
      bad "reversed guards"
  IO.println "Two printed pair reads and two dynamic vector reads with either allocation result."
  IO.println "Rejected claim, premise, label, truncation, missing facts, short proof and reversed guards."
