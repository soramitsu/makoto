import StatsRefinement
import DataBytes

/-! Decoded Echo observation. Exercise the constructor, the two actual field
    writes in standalone calls, and the four returns to the package test.
    This is a finite execution check. It does not close any proof goals. -/
open Makoto.S1 Schema Raw Full StatsRefinement
set_option autoImplicit false

private def fail {α : Type} (s : String) : IO α := throw (IO.userError s)

private def fixture (bytes : List UInt8) : Option Program := do
  let tree ← jsonAt (bytes.length+1) bytes
  guard (Windows.CoreBytes.encode (bytes.length+1) tree = some (packQuick bytes))
  Schema.decode tree

private theorem canonical (bytes : List UInt8) : fixture bytes = decodeAll bytes := by
  simp only [fixture,decodeAll,decodeAt,packQuickEq]

private def function (p : Program) (name : String) : IO (Func × Nat) := do
  let [(f,i)] := p.fns.zipIdx.filter fun (f,_) =>
      f.name.modName == "echo" && f.name.name == name
    | fail s!"expected one echo::{name}"
  unless f.body.isSome do fail s!"body of {name}"
  return (f,i)

private def run (p : Program) (fid : Nat) (args : List Value) : IO Calls.Good := do
  match Calls.enter p fid args ⟨256,4⟩ 512 with
  | .success out => return out
  | .rejected _ site ticks => fail s!"function {fid} failed at {site} after {ticks} steps"

private def stored (a : Calls.State) (k : Nat) := a.live.store.locals[k]?.getD empty

private def observe (p : Program) : IO Unit := do
  let (constructor,cid) ← function p "empty_stats"
  let (record,rid) ← function p "record"
  let (test,tid) ← function p "records_keep_sent_below_received"
  let .Refined i := constructor.ret | fail "constructor type"
  let some l := recognize p i | fail "counter refinement"
  let some (.Refine d) := p.types[i]? | fail "refinement declaration"
  let some (.Struct b) := p.types[l.base]? | fail "base declaration"
  unless d.name.modName == "echo" && d.name.name == "Stats" && l.word == .U64 &&
      b.fields.map (·.name) == ["received","sent"] &&
      record.params.head?.any (fun q => q.localId == 0 && q.mode == .RefMut) &&
      record.locals.head?.any (fun x => x.ty == .Refined i) &&
      test.locals[1]?.any (fun x => x.ty == .Refined i) do
    fail "Echo declaration or local type"
  let ⟨.Assign ⟨0,[.Field 1]⟩ (.Copy 17),22,_⟩ ::
      ⟨.Assign ⟨0,[.Field 0]⟩ (.Copy 8),21,_⟩ :: _ := (record.body.getD []).reverse.drop 1
    | fail "record writes"
  let .Binary .Le left right := d.pred.kind | fail "predicate"
  let reversed := {d with pred := {d.pred with kind := .Binary .Le right left}}
  let changed := {p with types := p.types.set i (.Refine reversed)}
  unless (recognize changed i).isNone && fits p false 64 (.Refined i) (value l 1 2) &&
      !accepts p i (value l 1 2) do fail "reversed comparison or invalid pair"
  let initial ← run p cid []
  unless initial.value == value l 0 0 && accepts p i initial.value do fail "initial pair"
  let m := maximum l
  let trials : List (Int × Int × Int × Int) :=
    [(0,0,0,0),(0,0,5,9),(5,5,7,2),(12,7,m,m),(m,m,1,1),
      (m-3,1,3,7),(m-3,1,4,7),(m,m-1,0,1),(m,m-1,0,2)]
  for (r,s,got,put) in trials do
    let old := value l r s
    unless accepts p i old do fail "invalid seed"
    let out ← run p rid [old,number got l.word,number put l.word]
    let _ :: second :: first :: _ := out.history.reverse | fail "short trace"
    let a := min (r + got) m
    let b := min (s + put) a
    unless out.value == unit && stored first 0 == value l a s &&
        stored second 0 == value l a b && stored out.memory 0 == value l a b &&
        accepts p i (stored first 0) && accepts p i (stored second 0) do
      fail s!"unexpected pair for ({r},{s}) + ({got},{put})"
  let out ← run p tid []
  let replies := (out.history.zip out.history.tail).filterMap fun (prev,next) =>
    if prev.live.fid == rid && next.live.fid == tid then some (stored next 1) else none
  unless replies == [value l 5 5, value l 12 7, value l m m, value l m m] &&
      replies.all (accepts p i) && out.value == unit do fail "test write-backs"
  IO.println s!"echo Stats {i} base {l.base} U64, constructor {cid}, record {rid} {trials.length} pairs, test {tid} {replies.length} write-backs, 2 controls"

def main (args : List String) : IO Unit := do
  let [path] := args | fail "expected Echo Core JSON"
  let some p := fixture (← IO.FS.readBinFile path).data.toList | fail "canonical Core"
  observe p
