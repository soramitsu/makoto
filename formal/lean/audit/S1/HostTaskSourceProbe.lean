import HostTaskSource

/-! Check separate allocator decisions and inputs for the two calls.
    The spawn decision is independent of either allocation decision. -/
open Makoto.S1 Schema Raw.Full HostLive HostReserve.VC.Scheduled
open HostReserve.VC.Scheduled.Pair
set_option autoImplicit false

private def obs : HostBox.Obs := fun _ _ => []
private def pick (i : Nat) (yes : Bool) : Decision obs :=
  ⟨i,yes,.offer yes (fun a => Host.fallback obs a.call a.initial)⟩

private def job (x : Int) (base fuel : Nat) : HostReserve.VC.Input :=
  ⟨5,[number x .I64],⟨4,1⟩,fuel,base,Effects.World.finite [],Calls.noInput⟩

private def root : Run obs := Tasks.initial 0 (.task .fork)
private def correct (x : Int) (base fuel : Nat) (granted : Bool) :
    HostReserve.VC.Scheduled.Answer → Bool
  | .limit => fuel < 4
  | .returned c s v =>
    fuel ≥ 4 && v == number x .I64 && s.calls.live.store.locals[0]? == some v &&
      s.next == base+1 && c.ticks == 4 && s.calls.live.store.retired == (if granted then [1] else []) &&
      c.saved.isEmpty && s.calls.saved.isEmpty && s.stock.isEmpty

private def trial (p : Schema.Program) (order n m : Nat) (spawn l r : Bool) : Bool := Id.run do
  let a := job (-41) 7 n
  let b := job 902 17 m
  let x := pick 1 l
  let y := pick 2 r
  let xs := List.replicate 16 x
  let ys := List.replicate 16 y
  let ds := pick 1 spawn :: (match order with
    | 0 => xs ++ ys ++ xs
    | 1 => ys ++ xs
    | _ => (List.replicate 16 [x,y]).flatten)
  let .exit (.done parent other) := run p a b ds root | return false
  unless correct (-41) 7 n l parent && Pair.count p a b ds root ≤ ceiling a b do return false
  match other with
  | none => return !spawn
  | some w => return spawn && correct 902 17 m r w

private def failCheck {α : Type} (s : String) : IO α := throw (IO.userError s)

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCheck "expected contract Core"
  let bs := (← IO.FS.readBinFile path).data.toList
  let some p := HostReserve.StaticBox.Keep.verify bs | failCheck "program"
  unless HostReserve.Bridge.declarations p && GateRaw.Drive.bodyless p do failCheck "declarations"
  for spawn in [true,false] do
    for order in [0:3] do
      for l in [true,false] do
        for r in [true,false] do
          for (n,m) in [(4,4),(3,4),(4,3),(0,0),(44,44)] do
            unless trial p order n m spawn l r do
              failCheck s!"choice {order} {spawn} {l} {r} {n} {m}"
  IO.println "Scheduled allocation, 120 runs, both spawn answers, independent grants, 3 task orders, 5 fuel pairs"
