import HostFlowDynamicHeapSource
import HeapRecords

/-! An ordinary direct call wraps a fallible allocation. The caller's
    entry bound must survive either outcome. The second bound is on
    the value returned by the caller. -/
open Makoto.S1 Schema Raw Full HostLive StaticFlow Dynamic.Declared.Split.Plan
open CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows
set_option autoImplicit false
set_option maxRecDepth 8192

private def failureAt {α : Type} (msg : String) : IO α := throw (IO.userError msg)
private def span : Schema.Span := ⟨0,0,0⟩
private def word : Schema.Ty := .Int .I64
private def wrapped : Schema.Ty := .Option (.Box word)
private def input : Schema.Spec := ⟨.Lift ⟨.Local 0,word,span⟩,.MathInt,span⟩
private def resultSpec : Schema.Spec := ⟨.Lift ⟨.Result,word,span⟩,.MathInt,span⟩
private def relation (op : SpecBinOp) (x : Schema.Spec) (s : String) : Clause :=
  ⟨⟨.Binary op x ⟨.Int s,.MathInt,span⟩,.Bool,span⟩,.Inline,span⟩
private def upper : Clause :=
  ⟨⟨.Binary .Le resultSpec ⟨.IntMax .I64,.MathInt,span⟩,.Bool,span⟩,.Inline,span⟩
private def positive := relation .Gt input "0"

private def locals : List LocalDecl :=
  [⟨.Source "n" 0,word,false,false,span⟩,⟨.Temp 0,wrapped,false,false,span⟩]

private def callee (edit : Nat) : Func :=
  let code : Block :=
    [⟨.Call (some 1) (.Fn 0) [.Value (.Copy 0)] [],0,span⟩,⟨.Return (some (.Move 1)),1,span⟩]
  ⟨⟨"audit","try"⟩,true,false,false,false,[],[⟨0,.Value⟩],wrapped,locals,
    (if edit == 3 then [positive] else []),(if edit == 5 then [positive] else []),
    none,[],[.Alloc],some code,none,false,span⟩

private def caller (edit : Nat) : Func :=
  let id := if edit == 6 then 2 else if edit == 7 then 99 else 1
  let ghost := if edit == 10 then [input] else []
  let code : Block := [⟨.Call (some 1) (.Fn id) [.Value (.Copy 0)] ghost,0,span⟩] ++
    (if edit == 8 then [] else [⟨.Drop ⟨1,[]⟩,1,span⟩]) ++
    (if edit == 9 then [⟨.Ghost (.Assume positive.prop),3,span⟩] else []) ++
    [⟨.Return (some (.Copy 0)),2,span⟩]
  let pre := if edit == 2 || edit == 6 then [] else [positive]
  let post := if edit == 1 then relation .Lt input "0"
    else if edit == 12 then relation .Gt ⟨.Local 1,word,span⟩ "0" else positive
  let limit := if edit == 4 then relation .Lt resultSpec "0" else upper
  ⟨⟨"audit","stage"⟩,true,false,false,false,[],[⟨0,.Value⟩],word,locals,pre,[post,limit],
    none,[],(if edit == 11 then [] else [.Alloc]),some code,none,false,span⟩

private def program (g : Func) (edit : Nat) : Schema.Program :=
  ⟨"audit",["src/main.mkt"],[],[],[],[],[g,callee edit,caller edit],[],some 2⟩

private def bytes (p : Schema.Program) : IO (List UInt8) := do
  let some (n,w) := Windows.CoreBytes.encode 512 (Schema.encode p) | failureAt "encoding"
  return (List.range n).map fun j => (w >>> (8*j)).toUInt8

namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.HeapAudit.CheckedExample
open Raw.Full.Goal

/-- Independently prove the two source clauses for any typed successful return.
    No facts about the outcome of the attempted allocation are assumed. -/
theorem stagePromise [Meaning] {p : Schema.Program} {args : List Full.Value}
    (req : Requires p (caller 0) args) {v : Full.Value}
    (out : Static.Has p false word v) (s : Store) :
    Promises p (caller 0) args s v := by
  have plain : ∀ q ∈ (caller 0).params, q.mode ≠ .RefMut := by simp [caller]
  unfold Promises Goal.Post
  rw [finalsPlain plain]
  intro c inside
  have member : c ∈ [positive,upper] := inside
  rcases List.mem_cons.mp member with first | second
  · subst c
    have pre := req.2 positive (by simp [caller])
    simp only [positive,relation,input,mean] at pre ⊢
    exact pre
  cases List.mem_singleton.mp second
  obtain ⟨i,rfl,range⟩ := Static.isNumber out
  simp only [upper,resultSpec,mean,meanBinary,judgedYes,image,number,Goal.label,List.map_nil,
    intOp,compared,Option.getD_some]
  simp [Data.inRange,Data.bits,Data.signed] at range
  change i ≤ 9223372036854775807
  omega

end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.HeapAudit.CheckedExample

private def obs : HostBox.Obs := fun _ _ => []

private def exercise (bs : List UInt8) (n : Int) (grant : Bool) : IO Unit := do
  let req : HostBox.Request obs :=
    ⟨2,[number n .I64],⟨5,2⟩,5,fun _ => grant,23,
      (fun _ a => Host.fallback obs a.call a.initial),Effects.World.finite [],Calls.noInput⟩
  let .success out := HostReserve.entry bs req | failureAt "execution"
  unless out.value == number n .I64 && out.state.ticks == 5 &&
      out.history.length == 5 && out.memory.next == 24 &&
      Calls.engine.books out.memory.host.calls == (if grant then [1] else []) do
    failureAt "wrong return, cost or retired name"
  for cut in [{req with budget := ⟨4,2⟩},{req with budget := ⟨5,1⟩},{req with fuel := 4}] do
    let .rejected .limit .. := HostReserve.entry bs cut | failureAt "missed limit"

def main : IO Unit := do
  let some op := Heap.Contracts.record word "i64" .BoxTryNew | failureAt "allocator"
  let bs ← bytes (program op 0)
  let some (p,a) := HeapAudit.verify bs 8 1 | failureAt "unverified audit"
  let costs := a.functions.map fun r => (r.id,r.cost.ticks,r.cost.depth,r.cost.draws,r.goals.length)
  unless a.claims.length == 2 && costs == [(1,2,1,1,0),(2,5,2,1,2)] do
    failureAt "missing body, goal or cost"
  if (generate p).isSome || (Generated.Automatic.check bs 8 1).isSome ||
      (HostReserve.StaticBox.Across.verify bs 8).isSome then failureAt "expected additional case"
  for n in [1,41,9223372036854775807] do
    for grant in [false,true] do exercise bs n grant
  for edit in [1,2,4,5] do
    let changed ← bytes (program op edit)
    let some (_,t) := HeapAudit.check changed 8 1 | failureAt s!"failed to generate {edit}"
    unless t.claims.length == (if edit == 5 then 3 else 2) &&
        (t.claims.filter (fun g => !HeapAudit.discharge g)).length == 1 &&
        (HeapAudit.verify changed 8 1).isNone do failureAt s!"missed invalid claim {edit}"
  for edit in [3,6,7,8,9,10,11,12] do
    let changed ← bytes (program op edit)
    unless (Raw.decodeAll changed).isSome do failureAt s!"undecodable edit {edit}"
    if (HeapAudit.check changed 8 1).isSome then failureAt s!"unsupported call or clause {edit}"
  if (HeapAudit.check bs 1 1).isSome then failureAt "exhausted scan"
  for changed in [bs.dropLast,bs ++ [10]] do
    if (HeapAudit.check changed 8 1).isSome then failureAt "byte edit"
  IO.println "Two checked bodies, two discharged postconditions, six returns and eighteen limits."
  IO.println "Four unverified claim sets, eight unsupported edits, one scan cutoff and two byte edits."
