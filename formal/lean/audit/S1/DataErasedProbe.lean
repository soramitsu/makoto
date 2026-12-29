import DataErasedScalar
import ErasedPrinter
open Makoto.S1 Schema Raw Full Goal
set_option autoImplicit false
set_option maxRecDepth 8192

private def failCase {α : Type} (s : String) : IO α := throw (IO.userError s)

private def branches : Nat → Block → List (Nat × GhostKind)
  | 0,_ => []
  | n+1,code => code.flatMap fun stmt =>
    match stmt.kind with
    | .Ghost k@(.If ..) => [(stmt.site,k)]
    | .If _ yes no => branches n yes ++ branches n no
    | .While head _ _ _ body _ => branches n head ++ branches n body
    | .Switch _ arms => arms.flatMap fun arm => branches n arm.body
    | _ => []

private def fresh (f : Func) : Sym :=
  let xs := Goal.params f.locals 0
  ⟨xs,[],xs.map fun x => some (.var x.name)⟩

private def direct (p : Schema.Program) (i : Nat) (same : Bool) : IO (List (Nat × Nat × Nat)) := do
  let mut seen := []
  let some f := p.fns[i]? | failCase "function"
  let some body := f.body | failCase "body"
  let σ := fresh f
  for (site,k) in branches 30 body do
    let n := f.locals.length
    let vs := List.replicate n 1
    let old := Goal.simple p f σ.cur site n vs σ (.Ghost k)
    let got := Erased.action p f σ.cur 64 site k n vs σ
    let some d := got | failCase s!"ghost {site}"
    let some τ := d.next | failCase "missing successor"
    unless d.used == 0 && d.vers == vs && d.exits.isEmpty && decide (τ.cur = σ.cur) &&
        old.isSome == same do failCase s!"erasure {site}"
    if let some before := old then
      let some oldNext := before.next | failCase "original successor"
      unless erasedRows p f d.goals == erasedRows p f before.goals &&
          decide (τ.facts = oldNext.facts) do failCase "changed guarded assertion"
    let laws := (d.goals.filter fun g => decide (g.cls = .lemmaLaw)).length
    seen := (site,d.goals.length,laws)::seen
  return seen.reverse

private def rows (p : Schema.Program) (i count : Nat) (same : Bool := false) : IO Unit := do
  let some f := p.fns[i]? | failCase "missing body"
  let some gs := Erased.goals p f 64 | failCase "unsupported body"
  unless (Goal.goals p f).isSome == same && gs.length == count do failCase "coverage"
  IO.println s!"function {i}"
  let original := gs.filter fun g => decide (g.cls ≠ .lemmaLaw)
  for row in erasedRows p f original do IO.println row

private def controls (bs : List UInt8) : IO Unit := do
  let some (p,f,gs) := Erased.generate bs 5 64 | failCase "fixture"
  unless gs.length == 9 && gs.all Erased.scalar do failCase "invalid fixture"
  if (Erased.generate (bs ++ [0]) 5 64).isSome || (Erased.goals p f 0).isSome then
    failCase "bad closure"
  let laws := gs.filter fun g => decide (g.cls = .lemmaLaw)
  unless laws.map (·.site) == [some 1,some 7] do failCase "missing laws"
  for g in laws do
    if Erased.scalar {g with hyps := g.hyps.dropLast} then failCase "lost branch premise"
  for g in gs do
    if Erased.scalar {g with claim := .prop false} then failCase "false claim"
  let some [first,second,last] := f.body | failCase "bad body"
  let .Ghost a := first.kind | failCase "first"
  let .If test₀ left₀ right₀ := a | failCase "bad branch"
  let .Ghost b := second.kind | failCase "second"
  let .AssertBy _ inner := b | failCase "bad local proof"
  let span := first.span
  let wrong : Spec := ⟨.Bool false,.Bool,span⟩
  let stmt := fun k => (⟨k,1,span⟩ : GhostStmt)
  let changed := fun k => {f with body := some [{first with kind := .Ghost k},second,last]}
  let bad := [GhostKind.If test₀ [stmt (.Assume wrong)] right₀,
    .If test₀ left₀ [stmt (.Assume wrong)],.If test₀ [stmt (.LemmaCall 44 [])] right₀,
    .If test₀ [stmt (.LemmaCall 0 [])] right₀,.If test₀ [stmt (.Let 0 wrong)] right₀]
  for k in bad do
    if (Erased.goals p (changed k) 64).isSome then failCase "unsupported ghost"
  let falseBranch := changed (.If test₀ [stmt (.Assert wrong .Auto)] right₀)
  let falseProof := {f with body := some [first,{second with kind := .Ghost (.AssertBy wrong inner)},last]}
  let some lemma₀ := p.lemmas[0]? | failCase "no lemma"
  let some c := lemma₀.ensures.head? | failCase "missing clause"
  let edit := fun l => {p with lemmas := p.lemmas.set 0 l}
  if (Erased.goals (edit {lemma₀ with body := none}) f 64).isSome then failCase "missing proof"
  for (prog,fn) in [(p,falseBranch),(p,falseProof),(edit {lemma₀ with ensures := [{c with prop := wrong}]},f)] do
    let some altered := Erased.goals prog fn 64 | failCase "missing negative question"
    if altered.all Erased.scalar then failCase "invalid proof passed"
  for x in [0,1,2,4294967295] do
    let arg := number x .U32
    let .success out := Full.enter p 5 [arg] ⟨3,1⟩ 3 | failCase "bad run"
    unless out.value == bit true && out.state.ticks == 3 &&
        out.history.map (·.locals) == [[arg],[arg],[arg]] do failCase "runtime effect"
  rows p 5 9

private def load (path : String) : IO Schema.Program := do
  let bs := (← IO.FS.readBinFile path).data.toList
  let some p := Erased.read bs | failCase "bad canonical bytes"
  return p

def main (paths : List String) : IO Unit := do
  let [prost,amount,echo,fixture] := paths | failCase "expected four Core files"
  let p ← load prost
  for (i,n) in [(41,11),(42,11),(44,8)] do rows p i n
  unless (← direct p 29 false) == [(12,6,3),(18,8,4)] do failCase "nested UTF-8"
  let amounts ← load amount
  unless (← direct amounts 9 false) == [(7,3,1),(16,3,1),(47,7,0)] &&
      (← direct amounts 13 false) == [(19,3,1),(31,3,1)] do failCase "amount"
  let ports ← load echo
  unless (← direct ports 17 true) == [(28,3,0)] do failCase "existing guard"
  rows ports 17 40 true
  controls (← IO.FS.readBinFile fixture).data.toList
