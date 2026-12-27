import HostTaskCount

/-! Replay alternating decisions, parent-first and worker-first.
    Check limits, refusal to spawn, early joins and repeated joins. -/
open Makoto.S1 Schema Raw.Full GateRaw HostLive HostReserve.VC.Scheduled
open HostReserve.VC.Scheduled.Pair
set_option autoImplicit false

private def obs : Obs := fun _ _ => []

private def respond (v : Fin 256) (a : HostLive.Site) :
    {r : Host.Reply // Host.Admitted obs a.call a.initial r} :=
  if h : a.call.op = .random ∧ a.call.n = 1 ∧ a.initial.buf.length = 1 then
    ⟨⟨0,[v]⟩,by
      simp [Host.Admitted,Host.rangeOK,Host.bounds,h.1,h.2.1,h.2.2,Host.shape,Host.endpoints,
        Host.success,Host.Inside,Host.deterministic]
      decide⟩
  else Host.fallback obs a.call a.initial

private def limits (depth fuel steps next : Nat) : Gate.Limits :=
  ⟨⟨steps,depth⟩,fuel,next,Effects.World.finite [some next.toUInt8],Calls.noInput⟩

private def decideAt (id : Nat) (spawn : Bool) (byte : Fin 256) : Decision obs :=
  ⟨id,spawn,.offer spawn (respond byte)⟩

private def root : Run obs := Tasks.initial 0 (.task .fork)

private def correct (answer : HostReserve.VC.Scheduled.Answer) (next : Nat) (value : Int) (ok : Bool) : Bool :=
  match answer with
  | .limit => !ok
  | .returned c s v =>
    ok && v == number value .U8 && s.world.history == [.rand] && s.stock.isEmpty &&
    s.next == next && c.saved.isEmpty && s.calls.saved.isEmpty

private def trial (p : Schema.Program) (grant : Bool) (order depth fuel steps : Nat)
    (okParent okChild : Bool) : Bool := Id.run do
  let parent := decideAt 1 grant 19
  let child := decideAt 2 grant 237
  let a := Gate.job (limits depth fuel steps 10) 6
  let b := Gate.job (limits depth fuel steps 20) 5
  let xs := List.replicate 100 parent
  let ys := List.replicate 100 child
  let decisions := match order with
    | 0 => xs ++ ys ++ xs
    | 1 => ys ++ xs
    | _ => (List.replicate 100 [parent,child]).flatten
  let ds := parent :: decisions
  let .exit (.done x other) := run p a b ds root | return false
  unless Pair.count p a b ds root ≤ ceiling a b do return false
  unless correct x 10 0 okParent do return false
  match other with
  | none => return !grant
  | some y => return grant && correct y 20 237 okChild

private def exactLimit (p : Schema.Program) (grant : Bool) (n m : Nat) : Bool := Id.run do
  let a := Gate.job (limits 3 n 1000 10) 6
  let b := Gate.job (limits 2 m 1000 20) 5
  let x := decideAt 1 grant 0
  let y := decideAt 2 grant 0
  let ds := List.replicate (n+8) x ++ List.replicate (m+8) y ++ [x,x]
  let .exit (.done .limit other) := run p a b ds root | return false
  let used := Pair.count p a b ds root
  match other with
  | some .limit => return grant && used == ceiling a b
  | none => return !grant && used == n + 5
  | _ => return false

private def controls (p : Schema.Program) : Bool := Id.run do
  let a := Gate.job (limits 3 220 160 0) 6
  let b := Gate.job (limits 2 220 160 7) 5
  let x := decideAt 1 true 29
  let y := decideAt 2 true 145
  let .running r := root | return false
  unless (tick p a b r y).isNone do return false
  let .running wait := run p a b (List.replicate 100 x) root | return false
  unless (tick p a b wait x).isNone do return false
  let .running both := run p a b (List.replicate 100 y) (.running wait) | return false
  unless (tick p a b both y).isNone do return false
  let some (.running joined) := tick p a b both x | return false
  unless (joined.tasks.read 2).isNone && (tick p a b joined y).isNone do return false
  unless (fire joined x 0 (.join 2 1 fun _ => .task .bad)).isNone do return false
  unless (fire both x 0 (.join 2 0 fun _ => .task .bad)).isNone do return false
  return true

private def failCheck {α : Type} (s : String) : IO α := throw (IO.userError s)

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCheck "expected gate.json"
  let bytes := (← IO.FS.readBinFile path).data.toList
  unless Bundle.Depth.verify bytes do failCheck "unverified release"
  let some p := Release.decode bytes | failCheck "bad Core"
  let cases := [(1,220,160,false,false),(2,220,160,false,true),(3,220,160,true,true),
    (9,220,160,true,true),(3,0,160,false,false),(3,220,0,false,false)]
  for grant in [false,true] do
    for order in [0:3] do
      for (depth,fuel,steps,l,r) in cases do
        unless trial p grant order depth fuel steps l r do
          failCheck s!"unexpected run {grant} {order} {depth} {fuel} {steps}"
    for n in [0,1,9,100,225] do
      for m in [0,1,29,100,203] do
        unless exactLimit p grant n m do failCheck s!"incorrect cost {grant} {n} {m}"
  unless controls p do failCheck "invalid scheduler transition"
  IO.println "gate: 50 exact limits, 36 schedules, 6 blocked or invalid transitions refused"
