import HostTlsSize
import HostReadyInputs

/-! Replay the original size clauses at each return and the checked cast
    on the positive branch. Exercise edits that preserve the timing and
    branch shape, and separate edits outside the admitted tree. -/
open Makoto.S1 Schema Raw Full Goal HostLive HostLive.Samples StaticFlow
set_option autoImplicit false
set_option maxRecDepth 8192

private def changed : StmtKind → StmtKind
  | .Let d (.Binary .Eq a b) => .Let d (.Binary .Ne a b)
  | .Let d (.Binary .Le a b) => .Let d (.Binary .Lt a b)
  | .Let d (.Binary .Gt a b) => .Let d (.Binary .Ge a b)
  | .Return _ => .Return (some (.Const (.Int "1" .I64)))
  | k => k

private def edit (atSite : Nat) : Block → Block
  | [] => []
  | ⟨.If c yes no,site,sp⟩::rest =>
    ⟨.If c (edit atSite yes) (edit atSite no),site,sp⟩::edit atSite rest
  | ⟨k,site,sp⟩::rest =>
    ⟨if site == atSite then changed k else k,site,sp⟩::edit atSite rest

private def reject (p : Schema.Program) (f : Func) (body : Block) (site : Nat) : IO Unit := do
  let g := {f with body := some (edit site body)}
  let q := {p with fns := p.fns.set 5 g}
  let some gs := HostQuestions.walk q g none | failCase s!"questions after edit {site}"
  unless gs.length == 13 && selection q [6,5] && TlsSize.verify q do failCase s!"shape after edit {site}"
  if gs.all Subset.Scalar.accepts || TlsRows.leaf q then failCase s!"accepted edit {site}"

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected TLS"
  let bs := (← IO.FS.readBinFile path).data.toList
  let some p := WindowRows.decode bs | failCase "TLS decode"
  unless TlsSize.verify p && TlsRows.verify p && TlsCover.verify p do failCase "size certificate"
  let some f := p.fns[5]? | failCase "size declaration"
  let some code := f.body | failCase "size body"
  let some qs := HostQuestions.walk p f none | failCase "size questions"
  let sites := [2,2,2,2,6,10,10,10,10,11,11,11,11]
  unless qs.map (·.site) == sites.map some && qs.all Subset.Scalar.accepts do failCase "original rows"
  for (q,i) in qs.zipIdx do
    if Subset.Scalar.accepts {q with claim := .prop false} then failCase s!"false claim {i}"
  for site in [0,2,3,7,10,11] do reject p f code site
  let x :: _ := code | failCase "first operation"
  let extra := x :: code
  let longer := {p with fns := p.fns.set 5 {f with body := some extra}}
  unless TlsSize.simple extra && Sequence.ticks max extra == 10 && !TlsSize.verify longer do
    failCase "changed step count"
  if TlsSize.simple [⟨.If (.Copy 2) [] [⟨.Call none (.Fn 5) [] [],0,x.span⟩],1,x.span⟩] then
    failCase "nested call accepted"
  IO.println "TLS size 13 questions, 13 false claims, 6 body edits, 2 tree controls, 9 steps and 94 fuel"
