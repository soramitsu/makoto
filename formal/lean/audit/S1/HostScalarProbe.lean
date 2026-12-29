import HostScalarWP
import HostLiveInputs
import DataBytes

/-! Use the real statements on synthetic typed stores. A live range
    needs both symbolic inequalities and concrete tickets. These
    stores are examples, with no claim of reachability from main. -/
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

open Goal HostLive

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

open HostQuestions
private def inspect (path : String) (expected counted ranged : Nat) : IO Unit := do
  let p ← program path
  let mut stats := (0,0)
  let mut loans := 0
  for f in p.fns do
    let some code := f.body | continue
    for stmt in gather code do
      let .Call (some dst) (.Fn i) args [] := stmt.kind | continue
      let some g := p.fns[i]? | failCase "expected callee"
      let some (.Host op) := g.intrinsic | continue
      unless (HostDispatch.response op).2 == .absent do continue
      let label := s!"{p.package} {f.name.name} {stmt.site} {g.name.name}"
      let s := Trial.initial f dst args
      let some a := prepare p f s stmt.kind | failCase s!"prepare {label}"
      unless typed p f s && a.dst == dst && a.callee == i && a.slot.isNone do
        failCase s!"bad site {label}"
      let n := f.locals.length
      let terms := f.locals.zipIdx.map fun (d,j) =>
        if (s.locals[j]?).any (·.live) then some (Term.var (.free j d.ty)) else none
      let facts := args.flatMap fun arg =>
        match arg with
        | .Shared ⟨j,[.Range l h]⟩ =>
          let read := fun (k : Nat) => (terms[k]?.join).getD (Term.int 0)
          [(read l).range .Usize,(read l).le (read h),(read h).le (read j).len]
        | _ => []
      let σ : Sym := {cur := terms,facts}
      let vers := List.replicate n 0
      let project := fun q c call u => HostQuestions.stmt q c [] none call n vers u
      let some o := project p f stmt σ | failCase s!"symbolic call {label}"
      let some τ := o.next | failCase s!"no successor {label}"
      let some ts := HostQuestions.inputs p f σ g 0 g.params args | failCase "inputs"
      let ret := Term.var (.free n g.ret)
      let fresh := Term.var (.free (n+1) g.ret)
      let some clause := scalarClause p op g ts ret | failCase "status"
      let some ws := wf p g.ret ret | failCase "well formed"
      unless σ.low n && τ.low (n+2) && o.used == 2 && o.goals.isEmpty &&
          decide (τ.at dst = some fresh ∧ τ.facts = facts ++ ws ++ [clause,fresh.eq ret]) do
        failCase s!"different facts {label}"
      let [post] := g.ensures | failCase "postconditions"
      let bad := {post with prop := {post.prop with kind := .Bool false}}
      for cs in [[],[bad],[post,post]] do
        let q := {p with fns := p.fns.set i {g with ensures := cs}}
        if (project q f stmt σ).isSome then failCase s!"bad clause {label}"
      let edited := StmtKind.Call (some n) (.Fn i) args []
      if (project p f {stmt with kind := edited} σ).isSome || (prepare p f s edited).isSome then failCase s!"bad slot {label}"
      let denied := {f with effects := []}
      if (project p denied stmt σ).isSome || (prepare p denied s stmt.kind).isSome then
        failCase s!"missing authority {label}"
      if !facts.isEmpty then
        if (project p f stmt {σ with facts := []}).isSome ||
            (prepare p f {s with tickets := []} stmt.kind).isSome then
          failCase s!"unchecked range {label}"
        loans := loans+1
      let w := Effects.World.finite [some 17]
      let reply := fun r => HostLive.step p f stmt.kind (fun _ _ => []) s w r
      let some (out,_) := reply ⟨-4095,[]⟩ | failCase s!"reply {label}"
      unless typed p f out && out.locals[dst]? == some (number (-4095) .I64) do
        failCase s!"wrong destination {label}"
      if (reply ⟨9223372036854775808,[]⟩).isSome || (reply ⟨-1,[0]⟩).isSome then
        failCase s!"bad reply {label}"
      stats := (stats.1 + 1,stats.2 + if op == .Send || op == .Write then 1 else 0)
  let visits := stats.1
  let transfers := stats.2
  unless visits == expected && transfers == counted && loans == ranged do failCase "changed scalar site count"
  let edits := 9*visits + 2*loans
  IO.println s!"{p.package} {visits} scalar calls, {transfers} counts, {loans} ranged calls, {edits} rejections"

def main (args : List String) : IO Unit := do
  let [files,echo,tls] := args | failCase "expected Files, Echo and TLS"
  inspect files 7 1 0
  inspect echo 6 1 0
  inspect tls 23 4 4
