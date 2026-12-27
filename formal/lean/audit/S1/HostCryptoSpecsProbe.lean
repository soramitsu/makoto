import HostCryptoSpecs

/-! Regenerate each private projection's single question and challenge
    its declaration, its exact syntax and the byte-level entry. -/
open Makoto.S1 Schema Raw Full Goal HostLive.StaticFlow CryptoSpecs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private def fail {α : Type} (msg : String) : IO α := throw (IO.userError msg)

private def inspect (p : Schema.Program) (i : Nat) : IO Unit := do
  let some s := p.specFns[i]? | fail "missing declaration"
  let some (_,tail) := table[i]? | fail "missing layout"
  let some [q] := SpecQuestions.goals p i | fail "wrong question count"
  let o := q.obligation
  unless matchesRow tail q && o.hyps.length == tail.length+1 do fail "wrong refinement"
  let changed : List SpecQuestions.Question :=
    [{q with refinement := false},
     ⟨{o with site := some 0},true⟩,
     ⟨{o with cls := .specWf},true⟩,
     ⟨{o with binders := o.binders.drop 1},true⟩,
     ⟨{o with hyps := o.hyps.drop 1},true⟩,
     ⟨{o with claim := .prop false},true⟩]
  for r in changed do
    if matchesRow tail r then fail "accepted changed question"
  let some d := s.locals[0]? | fail "missing first sequence"
  let mutations := [{s with name := {s.name with name := "unknown_input"}},
    {s with params := s.params.drop 1}, {s with body := ⟨.Local 1,s.body.ty,s.body.span⟩},
    {s with locals := s.locals.set 0 {d with ghost := true}}, {s with recursive := true},
    {s with ret := .Seq (.Int .U16)}]
  for t in mutations do
    if verify {p with specFns := p.specFns.set i t} then fail "accepted changed declaration"

def main (paths : List String) : IO Unit := do
  let [path] := paths | fail "expected crypto.json"
  let bs := (← IO.FS.readBinFile path).data.toList
  let some p := WindowRows.decode bs | fail "Core decoding"
  unless verifyBytes bs do fail "refinement verification"
  for i in List.range 3 do inspect p i
  if verify {p with specFns := p.specFns.reverse} ||
      verify {p with specFns := p.specFns.drop 1} ||
      verify {p with specFns := p.specFns ++ p.specFns.take 1} then fail "changed table"
  if verifyBytes (bs ++ [32]) then fail "accepted trailing byte"
  IO.println ("Crypto specification projections, 3 refinement questions, 12 parameter facts, " ++
    "18 changed declarations, 18 changed questions, 3 changed tables and trailing byte rejected")
