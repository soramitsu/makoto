import HostTypedMeaningRestored

/-! Recheck every generated claim using the path-sensitive comparison.
    Refuse loss of a path fact, changed call shapes and invalid domains. -/

open Makoto.S1
open Raw.Full.Goal WindowsMeaning
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows
open Ukehi Discharged
set_option autoImplicit false
set_option maxRecDepth 16384
open Transfer

private def bad {α : Type} (msg : String) : IO α := throw (IO.userError ("Workspace transfer " ++ msg))

private def question (t : Packet) (i : Nat) : IO Obligation := do
  let some (.obligation g) := (published t)[i]? | bad s!"position {i}"
  return g

private def remove (g : Obligation) (term : Term) : IO Unit := do
  unless term ∈ g.hyps do bad "missing original hypothesis"
  let edit := {g with hyps := g.hyps.filter (· != term)}
  if Transfer.check edit then bad "lost hypothesis accepted"

private def data : List Int → Term
  | [] => .nil
  | x::xs => .cons (.int x) (data xs)

private def exampleCall (xs : List Int) (i : Int) : Claim :=
  let s := Term.node (.Seq byte) .list (data xs)
  .example ((total s (.int i)).eq (.int 0))

private def hasCall : Claim → Bool
  | .example a => !Erased.mentions (· != 1) a
  | .obligation g => !Erased.dependsOn (· != 1) g

def main (args : List String) : IO Unit := do
  let [inputs] := args | bad "inputs"
  let bs := (← IO.FS.readBinFile (System.FilePath.mk inputs / "workspace.json")).data.toList
  let some (p,t) := Transfer.pass bs | bad "replay"
  unless p.package == "workspace" && (published t).length == 80 && (extra t).isEmpty do bad "count"
  unless ((published t).filter hasCall).length == 48 do bad "calls"
  let wf ← question t 6
  remove wf nonzero
  remove wf limits
  let branch ← question t 8
  if Transfer.check {branch with claim := (total updated (dec idx)).eq (.int 0)} then
    bad "unguarded specification predecessor"
  let entry ← question t 14
  remove entry lower
  remove entry upper
  if Transfer.check {entry with binders := entry.binders.filter (fun x => x.id != 0)} then
    bad "missing byte binder"
  let copy ← question t 51
  remove copy recurse
  let joined ← question t 54
  for fact in writeFacts do remove joined fact
  if Transfer.check {joined with claim := (total (v 7 Transfer.slice) (v 12 size)).eq (.int 0)} then
    bad "unguarded visit predecessor"
  unless reviewClaim (exampleCall [0,255] 1) do bad "literal guard"
  for (xs,i) in [([],0),([0],1),([1],-1),([256],0),([-1],0),(List.replicate 9 1,8)] do
    if reviewClaim (exampleCall xs i) then bad "out-of-domain total"
  if (Transfer.pass bs.dropLast).isSome then bad "truncated Core"
  IO.println "Transferred 80 Workspace claims to the guarded interpretation. Checked 48 claims using total and rejected 20 controls."
