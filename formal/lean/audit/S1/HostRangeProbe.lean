import HostStaticSequence
import HostReadyInputs

/-! Probe the actual casts, range checks and host calls on typed stores
    with no initial tickets. The stores are synthetic. This is a local
    check of each fragment and does not establish entry reachability. -/
open Makoto.S1 Schema Raw Full
set_option autoImplicit false
set_option maxRecDepth 8192

open HostLive.Samples (program failCase)
open Goal HostLive
open HostLive.RangeReady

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

private def seeded (base : Store) (n : Int) : Store :=
  {base with locals := base.locals.map fun
    | .node (.number _ .I64) [] => number n .I64
    | x => x}

private def ranges : Arg → Bool
  | .Shared ⟨_,[.Range ..]⟩ => true
  | _ => false

private def runCase (p : Schema.Program) (f : Func) (stmt : Stmt) (block : List Stmt)
    (dst i : Nat) (args : List Arg) (n : Nat) (label : String) : IO Nat := do
  let base := seeded (Trial.initial f dst []) n
  let st := ScalarReady.snapshot base
  let k := stmt.kind
  let count := (args.filter ranges).length
  unless base.tickets.isEmpty && typed p f base do failCase s!"seed {label}"
  if RangeReady.check p f st k || (prepare p f base k).isSome then failCase s!"premature {label}"
  let some u := preceding p f st block | failCase s!"static fragment {label}"
  let some post := StaticSite.sequence p f (Calls.viewsOf f) (block ++ [stmt]) st |
    failCase s!"static call sequence {label}"
  unless decide (post = StaticWrite.after u dst none) do failCase s!"successor {label}"
  let .ok s := execute f base block | failCase s!"dynamic fragment {label}"
  unless RangeReady.check p f u k && ticketSafe k s && typed p f s &&
      u.index.length == count && s.tickets.length == 2*count do
    failCase s!"measurements {label}"
  let some a := prepare p f s k | failCase s!"dynamic call {label}"
  unless a.dst == dst && a.callee == i && a.slot.isNone && a.old.isEmpty &&
      args.length == a.actuals.length do failCase s!"site {label}"
  let stale := {s with tickets := Data.Ticket.mk 0 [] dst 0 0 :: s.tickets}
  if ticketSafe k stale || (prepare p f stale k).isSome then failCase s!"status ticket {label}"
  let mut edits := 2
  for arg in args, actual in a.actuals do
    let .Shared ⟨r,[.Range lo hi]⟩ := arg | continue
    let .shared bs := actual | failCase s!"missing bytes {label}"
    let some root := s.locals[r]? | failCase s!"missing root {label}"
    let width := root.children.length
    unless width == 4096 && s.nat lo == some 0 && s.nat hi == some n &&
        bs.length == n && (HostLive.encode bs).children == root.children.take n &&
        Full.view s ⟨r,[.Range lo hi]⟩ true == some (HostLive.encode bs) do
      failCase s!"content {label}"
    let rest := u.index.erase (.Range lo hi,⟨r,[]⟩,some width)
    if RangeReady.check p f {u with index := rest} k ||
        RangeReady.check p f {u with index := (.Range lo hi,⟨r,[]⟩,some (width+1)) :: rest} k then
      failCase s!"static width {label}"
    edits := edits + 2
    for (endpt,v) in [(lo,0),(hi,n)] do
      let mark := Data.Ticket.mk r [] endpt width v
      let keep := s.tickets.erase mark
      for ts in [keep,{mark with width := width+1}::keep,{mark with index := v+1}::keep,
                  {mark with root := f.locals.length}::keep,{mark with path := [0]}::keep] do
        if (prepare p f {s with tickets := ts} k).isSome then failCase s!"changed ticket {label}"
        edits := edits + 1
  let some (out,_) := HostLive.step p f k (fun _ _ => []) s (Effects.World.finite [])
      ⟨-4095,[]⟩ | failCase s!"reply {label}"
  unless typed p f out && out.locals[dst]? == some (number (-4095) .I64) &&
      out.tickets == s.tickets && (prepare p f out k).isSome do failCase s!"repeat {label}"
  return edits

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected TLS Core JSON"
  let p ← program path
  unless p.package == "tls" do failCase "expected TLS package"
  let mut found : List (String × Nat × Nat) := []
  let mut edits := 0
  for f in p.fns do
    let some code := f.body | continue
    for (prior,stmt) in gather [] code do
      let .Call (some dst) (.Fn i) args [] := stmt.kind | continue
      let some g := p.fns[i]? | failCase "missing callee"
      let some (.Host op) := g.intrinsic | continue
      unless (HostDispatch.response op).2 == .absent && args.any ranges do continue
      let count := (args.filter ranges).length
      let block := (prior.take (2*count)).reverse
      let label := s!"{f.name.name} {stmt.site} {g.name.name}"
      unless f.locals.all (Static.boundSlot p) && Static.bounded p 64 f.ret &&
          block.length == 2*count do failCase s!"declarations {label}"
      for (x,j) in block.zipIdx do
        let ok := match x.kind with
          | .Let _ (.Cast (.Copy _) .Usize false) => j % 2 == 0
          | .RangeCheck ⟨_,[]⟩ (.Const (.Int "0" .Usize)) (.Copy _) _ _ => j % 2 == 1
          | _ => false
        unless ok do failCase s!"fragment shape {label}"
      for n in [0,17,4096] do
        edits := edits + (← runCase p f stmt block dst i args n s!"{label} {n}")
      for (n,fault) in [(-1,Fault.overflow),(4097,Fault.bounds)] do
        let base := seeded (Trial.initial f dst []) n
        unless typed p f base && (preceding p f (ScalarReady.snapshot base) block).isSome do
          failCase s!"fault seed {label}"
        let .error e := execute f base block | failCase s!"invalid range {label}"
        unless e == fault do failCase s!"fault class {label}"
        edits := edits + 1
      found := (f.name.name,stmt.site,count)::found
  let expected := [("upgrade",37,1),("upgrade",51,3),("serve",53,2),("serve",61,3)]
  unless found.length == 4 && expected.all found.contains && edits == 356 do
    failCase s!"changed coverage {found} {edits}"
  IO.println "tls 4 scalar calls, 9 ranges, lengths 0/17/4096, 12 replies and repeats, 356 controls"
