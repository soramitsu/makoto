import HostStep

/-! Execute the actual call statements on synthetic, typed stores. This
    observer checks the effect, status and full write window for two
    consecutive replies at each site. It does not assume the test stores
    are reachable from the package entry point. -/
namespace Makoto.S1.HostLive.Trial
open Schema Raw Full
set_option autoImplicit false

private def seed (j : Nat) (n : Nat) : Host.Bytes :=
  (List.range n).map fun i => ⟨(i+j)%251,by omega⟩

private def slot (j : Nat) (d : LocalDecl) : Full.Value :=
  if d.ghost then empty else match d.ty with
  | .Int .I64 => number 17 .I64
  | .Int t => number 1 t
  | .Array (.Int .U8) n => encode (seed j n)
  | .Slice (.Int .U8) => encode (seed j 128)
  | _ => empty

def initial (f : Func) (dst : Nat) (args : List Arg) : Full.Store := Id.run do
  let mut s : Full.Store :=
    {locals := (f.locals.zipIdx.map fun (d,j) => slot j d).set dst empty, retired := [117]}
  for arg in args do
    if let .Shared ⟨j,[.Range lo hi]⟩ := arg then
      let n := (s.locals[j]?.getD empty).children.length
      let b := min 4 n
      let locals := (s.locals.set lo (number 1 .Usize)).set hi (number b .Usize)
      s := {s with locals, tickets := Data.Ticket.mk j [] lo n 1 ::
        Data.Ticket.mk j [] hi n b :: s.tickets}
  return s

private def status : Host.Range → Int
  | .positive | .port | .der => 1
  | .signal => 2
  | .fixed n => n
  | _ => 0

private def observe : Host.Observe Inputs := fun op _ =>
  match (Host.shape op).window with
  | .fixed n => List.replicate n 92
  | _ => []

private def showBytes (bs : Host.Bytes) : String :=
  String.intercalate "," (bs.map fun b => toString b.val)

private def showArg : Actual → String
  | .shared bs => "b" ++ showBytes bs
  | .buffer i bs => s!"w{i}.{bs.length}"
  | .scalar _ z => s!"v{z}"

private def showInput : Input → String
  | .bytes bs => "b" ++ showBytes bs
  | .scalar z => s!"v{z}"

private def fail {α : Type} (where_ : String) : IO α := throw (IO.userError where_)

def checkSite (p : Schema.Program) (i : Nat) (f : Func) (stmt : Stmt) : IO Unit := do
  let .Call (some dst) (.Fn j) args [] := stmt.kind | fail "unexpected call form"
  let label := s!"{p.package} live {i} {stmt.site} {j}"
  let s := initial f dst args
  let some a := prepare p f s stmt.kind | fail s!"{label} refused"
  unless typed p f s do fail s!"{label} untyped seed"
  let w := Effects.World.finite [some 41]
  let c := a.call
  let (lo,hi) := Host.bounds c a.initial
  unless 0 ≤ lo && lo ≤ hi && hi ≤ (a.old.length : Int) do fail s!"{label} invalid test window"
  let width := (hi-lo).toNat
  let shape := Host.shape c.op
  let z := status shape.status
  let bad := fun x => (step p f stmt.kind observe s w x).isSome
  if bad ⟨9223372036854775808,List.replicate width 92⟩ ||
      bad ⟨-1,List.replicate (width+1) 0⟩ then fail s!"{label} accepted invalid reply"
  if Host.deterministic shape.window && bad ⟨z,List.replicate width 94⟩ then
    fail s!"{label} accepted inconsistent observation"
  if !s.tickets.isEmpty && (prepare p f {s with tickets := []} stmt.kind).isSome then
    fail s!"{label} accepted unchecked range"
  if (prepare p f {s with locals := s.locals.set dst (boxed 3 unit)} stmt.kind).isSome then
    fail s!"{label} overwrote an owner"
  let grants := (HostSignatures.effects a.op).map HostDispatch.lower
  let mut before := s
  let mut world := w
  for (code,b) in [(-4095,91),(z,92)] do
    let bytes : Host.Bytes := List.replicate width b
    let some (after,next) := step p f stmt.kind observe before world ⟨code,bytes⟩
      | fail s!"{label} refused reply {code}"
    let mut expected := s.locals.set dst (number code .I64)
    if let some l := a.slot then
      let patched := (a.old.take lo.toNat) ++ bytes ++ a.old.drop hi.toNat
      expected := expected.set l (encode patched)
    unless after.locals == expected && after.inventory == s.inventory &&
        after.tickets == s.tickets && typed p f after &&
        next.history == world.history ++ grants && next.cursor == w.cursor &&
        next.input 0 == some 41 && next.stdout.isEmpty && next.stderr.isEmpty do
      fail s!"{label} wrong result for {code}"
    before := after
    world := next
  let as := String.intercalate ";" (a.actuals.map showArg)
  let ins := String.intercalate ";" (c.inputs.map showInput)
  IO.println s!"{label} {c.start} {c.n} {lo} {hi} {z} [{as}] [{ins}]"

end Makoto.S1.HostLive.Trial
