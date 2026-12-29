import HostServeRows
import HostReadyInputs

/-! Challenge both inputs to the handshake join, its local error and
    assertion, the output length guards, ranges, and a return value.
    Each edited walk must still have the original number of rows. -/
open Makoto.S1 Schema Raw Full Goal HostLive HostLive.Samples StaticFlow
set_option autoImplicit false
set_option maxRecDepth 8192

private def questions (p : Schema.Program) (f : Func) : IO Unit := do
  let some gs := HostQuestions.walk p f none | failCase "server questions"
  let sites := [4,19,49,50,50,51,52,52,55,56,56,57,58,58,59,60,60,65,80,81,
    91,92,93,93,106,107,108,108,115,126,127]
  unless gs.map (·.site) == sites.map some && ServeRows.replay gs do failCase "question order"
  if ServeRows.replay gs.reverse || ServeRows.replay gs.tail then failCase "changed inventory"
  let mut drops := 0
  for ((g,r),j) in (gs.zip ServeRows.rules).zipIdx do
    if WindowRows.applies {g with claim := .prop false} r then failCase s!"false claim {j}"
    for h in r.premises do
      let rest := g.hyps.filter fun t => decide (t ≠ h)
      if WindowRows.applies {g with hyps := rest} r then failCase s!"missing premise {j}"
      drops := drops + 1
  unless drops == 114 do failCase s!"premise count {drops}"

private def changed : StmtKind → StmtKind
  | .Let d (.Use _) => .Let d (.Use (.Const (.Int "1" .I64)))
  | .Let d (.Binary .Le a b) => .Let d (.Binary .Gt a b)
  | .Ghost (.Assert prop hint) => .Ghost (.Assert {prop with kind := .Bool false} hint)
  | .RangeCheck q lo _ d e => .RangeCheck q lo (.Const (.Int "4097" .Usize)) d e
  | .Return _ => .Return (some (.Const (.Int "27" .U8)))
  | k => k

private def edit (atSite : Nat) : Block → Block
  | [] => []
  | ⟨.If c yes no,site,sp⟩::rest =>
    ⟨.If c (edit atSite yes) (edit atSite no),site,sp⟩::edit atSite rest
  | ⟨k,site,sp⟩::rest =>
    ⟨if site == atSite then changed k else k,site,sp⟩::edit atSite rest

private def reject (p : Schema.Program) (f : Func) (body : Block) (site : Nat) : IO Unit := do
  let g := {f with body := some (edit site body)}
  let q := {p with fns := p.fns.set 8 g}
  let some gs := HostQuestions.walk q g none | failCase s!"questions after edit {site}"
  unless gs.length == 31 && selection q [8,6,5] do failCase s!"lost selection after {site}"
  if ServeRows.replay gs then failCase s!"accepted server edit {site}"

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected TLS"
  let bs := (← IO.FS.readBinFile path).data.toList
  unless ServeRows.verifyBytes bs do failCase "server certificate"
  let some p := WindowRows.decode bs | failCase "TLS decode"
  let some f := p.fns[8]? | failCase "server function"
  let some code := f.body | failCase "server body"
  if selection p [8,6] || selection p [8,5] || Ceiling.scan p 96 1 code then
    failCase "missing callee or short depth"
  questions p f
  for site in [46,54,62,65,85,93,100,108,127] do reject p f code site
  let some d := f.locals[0]? | failCase "mode parameter"
  if ServeRows.signature {f with params := [⟨0,.Ref⟩]} ||
      ServeRows.signature {f with locals := f.locals.set 0 {d with ty := .Int .I8}} ||
      ServeRows.signature {f with ret := .Int .I64} then failCase "changed signature"
  IO.println "TLS serve 31 questions, 31 false claims, 114 dropped premises, 9 body edits, 3 signature edits"
