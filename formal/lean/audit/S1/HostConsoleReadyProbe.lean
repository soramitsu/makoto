import HostStackConsole
import HostReadyInputs

/-! Execute the real print calls in typed synthetic stores. For every
    ranged print, include the actual preceding checks and start without
    tickets. No entry reachability or external device is asserted. -/
open Makoto.S1 Schema Raw Full HostLive
open HostLive.Samples (program failCase)
set_option autoImplicit false

private def obs : Machine.Obs := fun _ _ => []
private def tape : Machine.Tape obs := fun _ a => Host.fallback obs a.call a.initial

/- Only use predecessors in the same block. -/
mutual
private def gather : List Stmt → List Stmt → List (List Stmt × Stmt)
  | _,[] => []
  | prior,x::xs => (prior,x) :: (nested x ++ gather (x::prior) xs)
private def nested : Stmt → List (List Stmt × Stmt)
  | ⟨.If _ yes no,_,_⟩ => gather [] yes ++ gather [] no
  | ⟨.While head _ _ _ body _,_,_⟩ => gather [] head ++ gather [] body
  | ⟨.Switch _ arms,_,_⟩ => branches arms
  | _ => []
private def branches : List SwitchArm → List (List Stmt × Stmt)
  | [] => []
  | ⟨_,body⟩::ts => gather [] body ++ branches ts
end

private def run (path pkg : String) (old bytes ranges : Nat) : IO Unit := do
  let p ← program path
  unless p.package == pkg do failCase "unexpected package"
  let mut other := 0
  let mut read := 0
  let mut measured := 0
  for (f,fid) in p.fns.zipIdx do
    let some body := f.body | continue
    for (prior,x) in gather [] body do
      let .Call dst (.Fn i) args ghosts := x.kind | continue
      let some g := p.fns[i]? | failCase "missing callee"
      let some o := Calls.printSite p dst i args ghosts | continue
      let label := s!"{pkg}/{fid}/{x.site}"
      let seed := Trial.initial f f.locals.length []
      let start := ScalarReady.snapshot seed
      unless typed p f seed && seed.tickets.isEmpty do failCase s!"seed {label}"
      let mut code : List Stmt := []
      if let .bytes ⟨r,[.Range lo hi]⟩ := o then
        let n := if pkg == "crypto" then 1 else 2
        code := (prior.take n).reverse
        let some ⟨.RangeCheck target _ _ a b,_,_⟩ := code.getLast? | failCase s!"range {label}"
        unless target.localId == r && target.proj.isEmpty && a == lo && b == hi &&
            !(StaticFlow.console p f start dst i args ghosts) && (o.event seed).isNone do
          failCase s!"premature event {label}"
      let some st := RangeReady.preceding p f start code | failCase s!"static predecessors {label}"
      let .ok s := RangeReady.execute f seed code | failCase s!"predecessors {label}"
      unless typed p f s && StaticFlow.console p f st dst i args ghosts do failCase s!"refusal {label}"
      let some ⟨some post,[]⟩ := StaticFlow.block p f (fun _ => false) (code ++ [x]) start |
        failCase s!"statement block {label}"
      unless decide (post = st) do failCase s!"changed static state {label}"
      let some event := o.event s | failCase s!"event {label}"
      match o,event with
      | .bytes q,.inl xs =>
        let some (.shared bs) := readArg p f s (.Shared q) | failCase s!"no view {label}"
        unless xs == bs.map Fin.val && !xs.isEmpty do failCase s!"content {label}"
        if StaticFlow.console p f {st with whole := st.whole.set q.localId false} dst i args ghosts ||
            StaticFlow.console p f st dst i [.Mut q] ghosts then failCase s!"bad loan {label}"
        if !code.isEmpty then
          unless s.tickets.length == 2 && st.index.length == 1 &&
              xs.length == (if pkg == "crypto" then 96 else 17) &&
              !StaticFlow.console p f {st with index := []} dst i args ghosts do
            failCase s!"measured length {label}"
          for mark in s.tickets do
            if (o.event {s with tickets := s.tickets.erase mark}).isSome then
              failCase s!"missing ticket {label}"
          measured := measured + 1
        read := read + 1
      | .literal bs,.inl ys =>
        unless bs == ys do failCase s!"text {label}"
        other := other + 1
      | .scalar (.Int .I64) _,.inr (.Int .I64,.node (.number 17 .I64) []) =>
        other := other + 1
      | _,_ => failCase s!"event kind {label}"
      let m := Calls.boot f fid s ⟨3,1⟩
      let .ok d := Machine.perform p ⟨m,Effects.World.finite [some 33],tape⟩ x.kind |
        failCase s!"console failure {label}"
      unless d.data.calls.live.store.locals == s.locals && d.result.isNone &&
          d.data.calls.live.store.tickets == s.tickets && d.data.calls.live.store.retired == s.retired &&
          d.data.world.stdout.isEmpty && d.data.world.stderr.isEmpty &&
          d.data.world.history.isEmpty && d.data.world.input 0 == some 33 do failCase s!"state {label}"
      if StaticFlow.console p {f with effects := []} st dst i args ghosts ||
          StaticFlow.console p f st (some 0) i args ghosts ||
          StaticFlow.console {p with fns := p.fns.set i {g with body := some []}} f st dst i args ghosts then
        failCase s!"malformed console request {label}"
  unless other == old && read == bytes && measured == ranges do failCase s!"coverage {pkg}"
  IO.println s!"{pkg} {other+read} events, {read} byte views, {measured} ranges"

def main (paths : List String) : IO Unit := do
  let [gate,files,echo,tls,crypto] := paths | failCase "expected Gate, Files, Echo, TLS and Crypto"
  run gate "gate" 2 0 0
  run files "files" 3 2 0
  run echo "echo" 2 0 0
  run tls "tls" 6 5 4
  run crypto "crypto" 0 3 1
