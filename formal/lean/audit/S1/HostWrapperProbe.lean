import HostFlowPrefix
import HostReadyInputs

/-! Separate the shape of a wrapper from its checked signature and
    contract. Only the second check recognizes the released operation. -/
open Makoto.S1 Schema Raw HostLive HostLive.Samples StaticFlow
set_option autoImplicit false

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected Crypto"
  let p ← program path
  let some f := p.fns[7]? | failCase "missing sign_prefix"
  let some g := p.fns[10]? | failCase "missing host"
  let some code := f.body | failCase "missing wrapper body"
  let some h := Wrapper.recognize p code | failCase "rejected wrapper"
  unless Prefix.check p && p.package == "crypto" && f.name.name == "sign_prefix" &&
      h.callee == 10 && h.dst == 4 && h.first == 0 && h.last == 1 &&
      f.requires.length == 1 && f.ensures.length == 4 do failCase "changed declaration"
  let [call,ret] := code | failCase "wrong body"
  let wrong : Stmt := {ret with kind := .Return (some (.Copy 3))}
  let move : Stmt := {ret with kind := .Return (some (.Move 4))}
  let send := fun d i => {call with kind := .Call d (.Fn i) h.actuals []}
  let changed := fun (body : Block) => {p with fns := p.fns.set 7 {f with body := some body}}
  let bad := [[],[call],[ret],[ret,call],[call,call,ret],[call,wrong],[call,move],
    [send none 10,ret],[send (some 3) 10,ret],[send (some 4) 7,ret],
    [send (some 4) p.fns.length,ret]]
  for edited in bad do
    if (Wrapper.recognize p edited).isSome || Prefix.check (changed edited) then
      failCase "accepted bad wrapper"
  for alt in [{g with intrinsic := none},{g with body := some code}] do
    let q := {p with fns := p.fns.set 10 alt}
    if (Wrapper.recognize q code).isSome || Prefix.check q then failCase "bad host"
  -- A body may have the right shape and still fail the contract or
  -- the static checks. Test the separation on the unchanged wrapper.
  let mut refused := 0
  for alt in [{f with params := []},{f with requires := []},{f with ensures := []},
      {f with ensures := f.ensures.reverse},{f with effects := [.Fs]}] do
    let q := {p with fns := p.fns.set 7 alt}
    if (Wrapper.recognize q code).isNone || Prefix.check q then failCase "bad declaration"
    refused := refused+1
  for i in [:f.ensures.length] do
    if Prefix.check {p with fns := p.fns.set 7 {f with ensures := f.ensures.eraseIdx i}} then
      failCase "missing clause"
    refused := refused+1
  unless bad.length == 11 && refused == 9 do failCase "missing mutations"
  IO.println "crypto sign_prefix, 1 precondition, 4 postconditions, 13 shape and 9 declaration controls"
