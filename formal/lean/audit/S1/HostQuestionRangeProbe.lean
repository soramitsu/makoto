import HostQuestionRangeLoan
import DataBytes

/-! Mutation tests for the release inputs of the optional host
    comparison. The static package verdict is checked separately. -/
open Makoto.S1 Schema Raw Full
set_option autoImplicit false
set_option maxRecDepth 8192

private def failCase {α : Type} (s : String) : IO α := throw (IO.userError s)

private def program (path : String) : IO Schema.Program := do
  let bytes := (← IO.FS.readBinFile path).data.toList
  let some tree := Raw.jsonAt (bytes.length+1) bytes | failCase "Core JSON"
  unless Windows.CoreBytes.encode (bytes.length+1) tree == some (Raw.packQuick bytes) do
    failCase "noncanonical Core"
  let some p := Schema.decode tree | failCase "Core"
  return p

open Goal HostQuestions HostLive

mutual
private def gather : List Stmt → List Stmt
  | [] => []
  | x::xs => x :: (nested x ++ gather xs)
private def nested : Stmt → List Stmt
  | ⟨.If _ yes no,_,_⟩ => gather yes ++ gather no
  | ⟨.While head _ _ _ body _,_,_⟩ => gather head ++ gather body
  | ⟨.Switch _ arms,_,_⟩ => branches arms
  | _ => []
private def branches : List SwitchArm → List Stmt
  | [] => []
  | ⟨_,body⟩::ts => gather body ++ branches ts
end

private def usesRange (r a b : Nat) : Stmt → List (Nat × Nat)
  | ⟨.Call _ (.Fn i) args [],_,_⟩ => args.zipIdx.filterMap fun
    | (.Shared ⟨j,[.Range l h]⟩,k) => if j == r && l == a && h == b then some (i,k) else none
    | _ => none
  | _ => []

private def run (p : Schema.Program) (f g : Func) (site r a b k : Nat)
    (lo hi : Schema.Operand) (width val : Nat) : IO Unit := do
  let fault := fun msg => failCase (α := Unit) s!"{f.name.name}, site {site} length {val}, {msg}"
  let bs : Host.Bytes := (List.range width).map fun i => ⟨i % 256, Nat.mod_lt _ (by decide)⟩
  let buf : Term := .var (.free 0 (.Array (.Int .U8) width))
  let base := (List.replicate f.locals.length none).set r (some buf)
  let slots := (List.replicate f.locals.length Raw.Full.empty).set r (encode bs)
  let (terms,values) := match hi with
    | .Copy j => (base.set j (some (.int val)),slots.set j (number val .Usize))
    | _ => (base,slots)
  let σ : Sym := {cur := terms}
  let src : Store := {locals := values}
  let q : Schema.Place := ⟨r,[]⟩
  let arg := Arg.Shared ⟨r,[.Range a b]⟩
  let vers := List.replicate f.locals.length 0
  let some o := checkRange p f site 1 vers σ q lo hi a b | fault "range generation failed"
  let some τ := o.next | fault "missing continuation"
  unless o.used == 2 && o.goals.length == 2 && τ.low 3 do fault "changed version count or goals"
  let symbolic := fun u => pass p f u g k .Ref arg
  unless decide (symbolic τ = some (.loan buf (endpoint 1) (endpoint 2))) do fault "symbolic loan"
  for j in [r,a,b] do
    if (symbolic {τ with cur := τ.cur.set j (some (.int 19))}).isSome then fault "stale version"
  let stmt := StmtKind.RangeCheck q lo hi a b
  let .ok d := Calls.inside f src stmt | fault "actual check rejected"
  unless typed p f src && typed p f d.data do fault "untyped state"
  let load := fun u => readArg p f u arg
  unless decide (load d.data = some (.shared (bs.take val))) &&
      view d.data ⟨r,[.Range a b]⟩ true == some (encode (bs.take val)) do fault "wrong bytes"
  for j in [0,1] do
    if (load {d.data with tickets := d.data.tickets.eraseIdx j}).isSome then fault "missing ticket"
  if (load {d.data with locals := d.data.locals.set b (number (val+1) .Usize)}).isSome then
    fault "changed index"
  let bad := StmtKind.RangeCheck q lo (.Const (.Int (toString (width+1)) .Usize)) a b
  let .error .bounds := Calls.inside f src bad | fault "oversize accepted"

private def inspect (path : String) (total count : Nat) : IO Unit := do
  let p ← program path
  let mut stats := (0,0)
  for f in p.fns do
    let some code := f.body | continue
    let all := gather code
    for stmt in all do
      let .RangeCheck q lo hi a b := stmt.kind | continue
      stats := (stats.1 + 1,stats.2)
      unless q.proj.isEmpty && stays lo && stays hi do failCase "unsupported operand"
      let .Const (.Int "0" .Usize) := lo | failCase "changed low endpoint"
      let some d := f.locals[q.localId]? | failCase "missing source declaration"
      let .Array (.Int .U8) width := d.ty | failCase "expected byte array"
      let [(i,k)] := all.flatMap (usesRange q.localId a b) | failCase "lost or repeated range"
      let some g := p.fns[i]? | failCase "missing callee"
      let some ⟨_,.Ref⟩ := g.params[k]? | failCase "changed mode"
      let trials ← match hi with
        | .Copy _ => pure [0,width / 2 + 1,width]
        | .Const (.Int "96" .Usize) => pure [96]
        | _ => failCase "changed high endpoint"
      for n in trials do
        run p f g stmt.site q.localId a b k lo hi width n
        stats := (stats.1,stats.2 + 1)
  let sites := stats.1
  let runs := stats.2
  unless sites == total && runs == count do failCase s!"expected {total} checks and {count} runs"
  IO.println s!"{sites} checked ranges, {runs} byte loans and {7*runs} refusal controls"

def main (args : List String) : IO Unit := do
  let [tls,echo,crypto] := args | failCase "expected tls.json echo.json crypto.json"
  inspect tls 14 42
  inspect echo 3 9
  inspect crypto 1 1
