import HostScalarReady
import HostReadyInputs

/-! Compare static preparation with the actual scalar sites using typed
    synthetic stores. The states witness the premises at each statement.
    Reachability from program entry is a separate question. -/
open Makoto.S1 Schema Raw Full
set_option autoImplicit false
set_option maxRecDepth 8192

open HostLive HostLive.Samples

private def inspect (path package : String) (accepted windows outputs rejected : Nat) : IO Unit := do
  let p ← program path
  unless p.package == package do failCase s!"expected {package}"
  let mut good := 0
  let mut ranged := 0
  let mut buffers := 0
  let mut edits := 0
  for f in p.fns do
    let some code := f.body | continue
    for stmt in gather code do
      let .Call _ (.Fn i) _ _ := stmt.kind | continue
      let some g := p.fns[i]? | failCase "missing callee"
      let some (.Host op) := g.intrinsic | continue
      let .Call (some dst) _ args [] := stmt.kind | failCase "unexpected host call shape"
      let label := s!"{p.package} {f.name.name} {stmt.site} {g.name.name}"
      let s := Trial.initial f dst args
      let st := ScalarReady.snapshot s
      let check := fun kind => ScalarReady.check p f st kind
      if (HostDispatch.response op).2 != .absent then
        if check stmt.kind then failCase s!"writable output {label}"
        buffers := buffers + 1
        continue
      unless typed p f s do failCase s!"untyped sample {label}"
      let some a := prepare p f s stmt.kind | failCase s!"missing dynamic preparation {label}"
      unless a.slot.isNone && a.old.isEmpty && a.dst == dst && a.callee == i do
        failCase s!"wrong dynamic result {label}"
      if args.any (fun arg => match arg with | .Shared ⟨_,[.Range ..]⟩ => true | _ => false) then
        if check stmt.kind then failCase s!"unchecked range {label}"
        ranged := ranged + 1
        continue
      unless check stmt.kind && ScalarReady.ticketSafe stmt.kind s do failCase s!"static preparation {label}"
      let stale := {s with tickets := Data.Ticket.mk 0 [] dst 0 0 :: s.tickets}
      if ScalarReady.ticketSafe stmt.kind stale || (prepare p f stale stmt.kind).isSome then
        failCase s!"destination ticket {label}"
      if check (.Call (some f.locals.length) (.Fn i) args []) ||
          check (.Call (some dst) (.Fn i) (.Scratch 1 :: args) []) ||
          ScalarReady.check {p with fns := p.fns.set i {g with ret := .Int .U32}} f st stmt.kind then
        failCase s!"slot, arity or signature {label}"
      edits := edits + 4
      if !g.effects.isEmpty then
        if ScalarReady.check p {f with effects := []} st stmt.kind then failCase s!"effects {label}"
        edits := edits + 1
      for j in (args.flatMap mentions).eraseDups do
        if ScalarReady.check p f {st with whole := st.whole.set j false} stmt.kind then
          failCase s!"unavailable operand {label}"
        edits := edits + 1
      let some (out,_) := HostLive.step p f stmt.kind (fun _ _ => []) s (Effects.World.finite [some 17])
          ⟨-4095,[]⟩ | failCase s!"error reply {label}"
      unless typed p f out && out.locals[dst]? == some (number (-4095) .I64) do
        failCase s!"reply destination {label}"
      good := good+1
  unless good == accepted && ranged == windows && buffers == outputs && edits == rejected do
    failCase s!"changed site or control count for {package}"
  IO.println s!"{p.package} {good} prepared, {ranged} ranges and {buffers} writable calls excluded, {edits} edits rejected"

def main (paths : List String) : IO Unit := do
  let [files,echo,tls,gate,crypto] := paths | failCase "expected Files, Echo, TLS, Gate and Crypto"
  inspect files "files" 7 0 3 38
  inspect echo "echo" 6 0 3 39
  inspect tls "tls" 19 4 11 118
  inspect gate "gate" 0 0 1 0
  inspect crypto "crypto" 0 0 3 0
