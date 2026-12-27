import HostReadReady
import HostReadyInputs

/-! Apply ReadReady to the original decoded sites using conservative
    snapshots of typed stores. These are local tests. Neither the synthetic
    stores nor the replies are assumed reachable from package entry. -/
open Makoto.S1 Schema Raw Full
set_option autoImplicit false
set_option maxRecDepth 8192

open HostLive HostLive.ReadReady HostLive.Samples

private def test (p : Schema.Program) (f : Func) (op : HostOp) (dst i : Nat)
    (args : List Arg) (label : String) : IO Unit := do
  let k := StmtKind.Call (some dst) (.Fn i) args []
  let s := Trial.initial f dst args
  let st := ScalarReady.snapshot s
  unless typed p f s && check p f st k && ticketSafe k s do failCase s!"static {label}"
  let some j := ReadReady.slot args | failCase s!"no output {label}"
  let some a := prepare p f s k | failCase s!"prepare {label}"
  unless a.op == op && a.slot == some j && a.dst == dst && a.callee == i &&
      s.locals[j]? == some (encode a.old) do failCase s!"shape {label}"
  let obs : Host.Observe HostLive.Inputs := fun _ _ => []
  let w := Effects.World.finite []
  let (lo,hi) := Host.bounds a.call a.initial
  unless 0 ≤ lo && lo < hi && hi ≤ (a.old.length : Int) do failCase s!"window {label}"
  -- An error can still modify every byte in the declared window.
  let bytes : Host.Bytes := List.replicate (hi-lo).toNat 37
  let some (out,_) := HostLive.step p f k obs s w ⟨-1,bytes⟩ | failCase s!"error {label}"
  let some again := prepare p f out k | failCase s!"repeat {label}"
  unless typed p f out && check p f (ScalarReady.snapshot out) k && ticketSafe k out &&
      again.old == a.old.take lo.toNat ++ bytes ++ a.old.drop hi.toNat &&
      out.locals[dst]? == some (number (-1) .I64) do failCase s!"updated {label}"

  let shared := args.map fun x => match x with | .Mut q => .Shared q | _ => x
  let part := args.map fun x => match x with
    | .Mut q => .Mut {q with proj := [.Index dst]} | _ => x
  -- Five malformed calls, each rejected statically and dynamically.
  for (d,badArgs) in [(dst,shared),(dst,part),(dst,args ++ [.Mut ⟨j,[]⟩]),
      (dst,args.reverse),(j,args)] do
    let bad := StmtKind.Call (some d) (.Fn i) badArgs []
    if check p f st bad || (prepare p f s bad).isSome then
      failCase s!"bad call {label}"
  if check p f {st with whole := st.whole.set j false} k then
    failCase s!"uninitialized output {label}"
  -- The type check and the static view alone do not exclude these.
  for l in [j,dst] do
    let stale := {s with tickets := Data.Ticket.mk j [] l a.old.length 0 :: s.tickets}
    unless typed p f stale && check p f (ScalarReady.snapshot stale) k &&
        !ticketSafe k stale && (prepare p f stale k).isNone do
      failCase s!"ticket destination {label}"
  if (HostDispatch.response op).2 == .offset then
    -- A request outside the buffer prepares. Permitted replies all
    -- have a negative status and leave the buffer untouched.
    let request := StmtKind.Call (some dst) (.Fn i)
      (args.set 3 (.Value (.Const (.Int "18446744073709551615" .Usize)))) []
    unless check p f st request && ticketSafe request s do failCase s!"oversize type {label}"
    let some site := prepare p f s request | failCase s!"oversize prepare {label}"
    let some (t,_) := HostLive.step p f request obs s w ⟨-1,[]⟩ |
      failCase s!"oversize error {label}"
    unless site.call.n == 2^64-1 && t.locals[j]? == s.locals[j]? &&
        (HostLive.step p f request obs s w ⟨0,[]⟩).isNone do failCase s!"oversize {label}"

private def inspect (path name : String) (whole count offset fixed : Nat) : IO Unit := do
  let p ← program path
  unless p.package == name do failCase s!"expected {name}"
  let mut seenWhole := 0
  let mut seenCount := 0
  let mut seenOffset := 0
  let mut seenFixed := 0
  for f in p.fns do
    let some code := f.body | continue
    for stmt in gather code do
      let .Call (some dst) (.Fn i) args [] := stmt.kind | continue
      let some g := p.fns[i]? | failCase "missing declaration"
      let some (.Host op) := g.intrinsic | continue
      let label := s!"{name} {f.name.name} {stmt.site} {g.name.name}"
      match (HostDispatch.response op).2 with
      | .absent => continue
      | .all => seenWhole := seenWhole+1
      | .count => seenCount := seenCount+1
      | .offset => seenOffset := seenOffset+1
      | .fixed _ => seenFixed := seenFixed+1
      | _ => failCase s!"unexpected window {label}"
      test p f op dst i args label
  unless (seenWhole,seenCount,seenOffset,seenFixed) == (whole,count,offset,fixed) do
    failCase s!"unexpected calls {name}"
  let sites := whole + count + offset + fixed
  IO.println s!"{name} {sites} outputs prepared and repeated, {offset} oversized, {6*sites} static, {2*sites} ticket and {7*sites+offset} runtime rejections"

def main (args : List String) : IO Unit := do
  let [gate,files,echo,tls,crypto] := args | failCase "expected Gate, Files, Echo, TLS and Crypto"
  inspect gate "gate" 0 1 0 0
  inspect files "files" 2 0 1 0
  inspect echo "echo" 2 0 1 0
  inspect tls "tls" 9 0 2 0
  inspect crypto "crypto" 0 0 0 3
