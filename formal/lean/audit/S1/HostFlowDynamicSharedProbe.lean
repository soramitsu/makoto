import HostFlowDynamicSharedSource

/-! Decode synthetic canonical Core bytes for two exporters. Their selected
    draws are different. Every successful return must carry the selected
    payload, and one additional clause needs an explicit precondition.
    Exercise grant and denial failures separately. -/
open Makoto.S1 Schema Raw Full HostLive StaticFlow Dynamic.Declared.Split.Plan
open CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows
open HostReserve.Shared.Export (make leave)
set_option autoImplicit false
set_option maxRecDepth 8192

private def failCase {α : Type} (msg : String) : IO α := throw (IO.userError msg)
private def span : Schema.Span := ⟨0,0,0⟩
private def iface : SharedHeap.Interface := ⟨.Box (.Int .I64),"Box<i64>"⟩
private def handle : Schema.Ty := .Shared iface.ty
private def opt : Schema.Ty := .Option handle
private def booleanSpec (b : Bool) : Schema.Spec := ⟨.Bool b,.Bool,span⟩
private def localAt (j : Nat) : Schema.Spec := ⟨.Local j,iface.ty,span⟩
private def oldAt (j : Nat) : Schema.Spec := ⟨.Old (localAt j),iface.ty,span⟩
private def sameSpec (a b : Schema.Spec) : Schema.Spec := ⟨.Binary .Eq a b,.Bool,span⟩
private def boundAt (j : Nat) : Schema.Spec := ⟨.Bound j,handle,span⟩
private def inlineSpec (s : Schema.Spec) : Clause := ⟨s,.Inline,span⟩

private def matchResult (i : Nat) (yes no : Schema.Spec) (edit : Nat := 0) : Clause :=
  let binder : Schema.Binder := ⟨i,"owner",if edit == 7 then iface.ty else handle,none⟩
  let arms : List Schema.SpecArm := [⟨.Some (some binder),yes⟩,⟨.None,no⟩]
  let result : Schema.Spec := ⟨.Result,if edit == 8 then handle else opt,span⟩
  inlineSpec ⟨.Match result (if edit == 9 then arms.dropLast else arms),.Bool,span⟩

private def invalidDuty : Schema.Spec :=
  let zero : Schema.Spec := ⟨.Int "0",.MathInt,span⟩
  sameSpec ⟨.Binary .Div zero zero,.MathInt,span⟩ zero

private def releaseAt (d : Nat) : StmtKind := .Drop ⟨d,[]⟩

private def wrapper (last : Bool) (edit : Nat) : Func :=
  let head := [make 3 0 2,make 4 0 (if edit == 13 then 2 else 0)]
  let body := if last then head ++ [releaseAt 3,make 3 0 1,releaseAt 4] else
    head ++ [make 5 0 1,releaseAt 4,releaseAt (if edit == 19 then 3 else 5)]
  let ops := body ++ [leave (if edit == 14 then 4 else if edit == 19 then 5 else 3)]
  let code := ops.zipIdx.map fun x => Stmt.mk x.1 x.2 span
  let types := [iface.ty,iface.ty,iface.ty,opt,opt,opt]
  let locals := types.zipIdx.map fun x => LocalDecl.mk (.Temp x.2) x.1 false false span
  let src := if last then 1 else 2
  let relation := sameSpec (localAt src) (localAt 0)
  let pre := if last || edit == 3 then [] else [inlineSpec (if edit == 11 then invalidDuty else relation)]
  let first := if edit == 1 then sameSpec (boundAt 7) (oldAt 1)
    else if edit == 5 then booleanSpec false
    else if edit == 6 then sameSpec (boundAt 8) (oldAt src)
    else sameSpec (boundAt 7) (oldAt src)
  let denial := if edit == 2 then booleanSpec false else if edit == 10 then invalidDuty else booleanSpec true
  let other := matchResult 0 (sameSpec (boundAt 0) (oldAt 0))
    (if edit == 4 then booleanSpec false else relation)
  let post := [matchResult 7 first denial edit] ++ (if last then [] else [other])
  let f : Func := ⟨⟨"shared",if last then "latest" else "first"⟩,true,false,false,false,[],
    [⟨0,.Value⟩,⟨1,.Value⟩,⟨2,.Value⟩],opt,locals,pre,post,none,[],[.Alloc],
    some code,none,false,span⟩
  match edit with
  | 12 => {f with ensures := [inlineSpec (booleanSpec true)]}
  | 15 => {f with effects := []}
  | 16 => {f with params := f.params.modify 1 (fun q => {q with mode := .RefMut})}
  | _ => f

private def program (decl : Func) (edit : Nat) : Schema.Program :=
  let op := if edit == 17 then {decl with ensures := []} else decl
  let more := if edit == 18 then [{wrapper true 0 with body := none}] else []
  ⟨"shared",["src/main.mkt"],[],[],[],[],[op,wrapper false edit,wrapper true 0] ++ more,[],none⟩

private def bytes (p : Schema.Program) : IO (List UInt8) := do
  let some (n,w) := Windows.CoreBytes.encode 512 (Schema.encode p) | failCase "encoding"
  return (List.range n).map fun j => (w >>> (8*j)).toUInt8

namespace SharedAuditControls
open Goal
variable [Meaning] {p : Schema.Program} {f : Func} {args : List Full.Value} {s : Store}
    {cell : SharedHeap.Cell} {i k : Nat} {yes no : Schema.Spec}

theorem falseDenial
    (member : matchResult k yes (booleanSpec false) ∈ f.ensures) :
    ¬ Promises p f args s (SharedAudit.visible none) := by
  intro promises
  have impossible := promises _ member
  rw [show image (SharedAudit.visible none) = .node .none [] by
    simp only [SharedAudit.visible,image,Goal.label,List.map_nil,Option.getD_some]] at impossible
  simp only [matchResult,inlineSpec,booleanSpec,mean,meanArms,Goal.final,either,Matches,tagged,
    Image.yes,opt,Image.bool,Nat.reduceBEq,Bool.false_eq_true,if_false,if_true,Nat.zero_ne_one] at impossible
  cases impossible

theorem wrongPayload
    (member : matchResult k (sameSpec (boundAt k) (oldAt i)) no ∈ f.ensures)
    (distinct : image cell.value ≠ Goal.inputs args i) :
    ¬ Promises p f args s (SharedAudit.visible (some cell)) := by
  intro promises
  have impossible := promises _ member
  apply distinct
  simpa [matchResult,inlineSpec,sameSpec,boundAt,oldAt,localAt,mean,meanArms,Goal.final,either,
    Matches,tagged,SharedAudit.visible,image,Goal.label,opt,Goal.View.names,variantOf,
    Goal.View.parts,Goal.inside,chosen,Goal.View.bind,meanBinary,judgedYes,isBool,handle]
    using impossible

#print axioms falseDenial
#print axioms wrongPayload
end SharedAuditControls

private def oracle (mask i : Nat) := ((mask >>> (i-41)) % 2) == 1
private def prior (mask n : Nat) := ((List.range n).filter fun k => oracle mask (41+k)).length

private def payload := [boxed 57 (number 9 .I64),boxed 17 (number (-5) .I64),
  boxed 101 (number 9 .I64)]

private def exercise (bs : List UInt8) (p : Schema.Program) (fid : Nat) : IO Unit := do
  let draw := if fid == 1 then 0 else 2
  let some expected := payload[if fid == 1 then 2 else 1]? | failCase "payload"
  for mask in List.range 8 do
    let o := oracle mask
    let q : HostReserve.VC.Input :=
      ⟨fid,payload,⟨6,1⟩,6,41,Effects.World.finite [],Calls.noInput⟩
    let .success out := HostReserve.Shared.Export.entry bs iface q o
      | failCase s!"execution {fid} {mask}"
    let mem := out.memory
    let grants := prior mask 3
    match out.value,o (41+draw) with
    | some cell,true =>
      unless cell.id == 102 + prior mask draw && cell.value == expected do failCase "wrong payload"
    | none,false => pure ()
    | _,_ => failCase "wrong option"
    unless out.state.ticks == 6 && out.history.length == 6 && mem.data.next == 44 &&
        mem.cells.isEmpty && mem.data.store.ids.isEmpty &&
        mem.data.stock == List.range' (102+grants) (6-grants) &&
        (HostReserve.Shared.Export.owners out.value ++ mem.books).mergeSort ==
          [17,57,101] ++ List.range' 102 6 do failCase "partition"
    for cut in [{q with budget := ⟨6,0⟩},{q with budget := ⟨5,1⟩},{q with fuel := 5}] do
      let .rejected .limit .. := HostReserve.Shared.Export.enter p iface cut o
        | failCase "resource limit"

private def unresolved : Nat → List Nat
  | 1 | 5 => [0]
  | 2 => [1]
  | 3 => [2,3]
  | 4 => [3]
  | 19 => [0,2]
  | _ => []

def main : IO Unit := do
  let some decl := Heap.Contracts.record iface.ty iface.spelling .SharedTryNew | failCase "decl"
  let bs ← bytes (program decl 0)
  let some (p,t) := SharedAudit.verify bs iface 6 1 | failCase "unverified"
  let rows := t.logical.functions.map fun r => (r.1,r.2.length)
  unless rows == [(1,4),(2,2)] && (Discharged.published t.logical).length == 6 &&
      (Discharged.extra t.logical).isEmpty do failCase "missing clause or branch"
  if (HostReserve.Shared.Export.verify bs iface).isSome then failCase "expected additional coverage"
  for fid in [1,2] do exercise bs p fid
  for edit in List.range' 1 19 do
    let changed ← bytes (program decl edit)
    unless (decodeAll changed).isSome do failCase s!"undecodable edit {edit}"
    if (SharedAudit.verify changed iface 6 1).isSome then failCase s!"accepted edit {edit}"
    match SharedAudit.check changed iface 6 1 with
    | some (_,audit) =>
      let all := Discharged.published audit.logical
      let missing := (all.zipIdx.filter fun z => !(HeapAudit.discharge z.1)).map Prod.snd
      unless all.length == 6 && !missing.isEmpty && missing == unresolved edit do
        failCase s!"changed obligations {edit} {missing}"
    | none => unless (unresolved edit).isEmpty do failCase s!"missing negative audit {edit}"
  if (SharedAudit.check bs {iface with spelling := "Box<u64>"} 6 1).isSome ||
      (SharedAudit.check bs.dropLast iface 6 1).isSome ||
      (SharedAudit.check (bs ++ [0]) iface 6 1).isSome then failCase "interface or bytes"
  IO.println "Two decoded Shared exporters, six obligations, 16 oracle paths and 48 limits."
  IO.println "Six negative audits retained all six goals and reopened the expected branches."
  IO.println "Thirteen unsupported edits, one interface edit and two byte edits rejected."
