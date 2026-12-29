import EchoTransfer

/-! Repeated visits on the original Echo declarations with synthetic
    sockets, allocation draws, scheduler replies and cell identifiers. -/
open Makoto.S1 HostSpawn EchoSpawn EchoTransfer SharedCells
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (s : String) : IO α := throw (IO.userError s)

private def visits : List Visit :=
  [⟨20,some 8⟩,⟨21,none⟩,⟨22,none⟩,⟨23,some 9⟩,
   ⟨24,some 10⟩,⟨25,none⟩,⟨26,some 11⟩,⟨27,some 12⟩]

private def clean (parent : Snapshot) (locals : Frame) : Bool :=
  parent.grants.workers == [(3,7)] &&
  (List.range 50).all (fun i => samePayload (parent.slots i) (locals i))

def main (paths : List String) : IO Unit := do
  let [path] := paths | bad "expected Echo"
  let some p := EchoLock.decode (← IO.FS.readBinFile path).data.toList | bad "bad Core"
  unless EchoTransfer.check p do bad "changed Echo program"
  let a : Args := ⟨42,43,9,0,123⟩
  let s : Frame := fun i => if i == 5 then some (.num .i64 17) else none
  let built := EchoShared.Allocation.replay (fun _ => true) 17
    (setSlot s 7 (some EchoShared.Allocation.zeroStats)) a.mu a.count
  let some (19,none,base) := built | bad "failed setup"
  let q := enter base a [(3,7)]
  let some (t,workers) := repeatVisits p (fun _ => false) 19 9 q visits | bad "visit failed"
  let final := EchoDetach.failure (EchoTransfer.next q 27)
  unless clean t final.slots && workers.length == 5 do bad "parent"
  for (task,socket) in workers.zip [20,23,24,26,27] do
    let expected := EchoShared.child a.mu a.count socket a.limit
    unless task.grants.workers.isEmpty && task.grants.cells.length == 2 &&
        (List.range 50).all (fun i => samePayload (task.slots i) (expected i)) do bad "child"
  let some after := endSlots t.slots | bad "cleanup"
  for i in [:50] do
    let wanted := if i == 12 || i == 17 then none else final.slots i
    unless samePayload (after i) wanted do bad "damaged local"
  let invalid := fun (src : Snapshot) (v : Visit) =>
    (launch p (fun _ => true) 19 9 src v).isSome
  let attempt : Visit := ⟨44,some 20⟩
  if invalid t ⟨44,some 3⟩ || invalid t ⟨9223372036854775808,some 20⟩ ||
      invalid {t with grants := {cells := [a.mu]}} attempt then bad "conflict, bounds or missing grant"
  for i in [31,32,33,34,35] do
    if invalid {t with slots := setSlot t.slots i (some (.task 1))} attempt then bad "occupied"
  IO.println "Echo transfer 8 visits, 5 workers, 3 refusals, 2 drops and 8 invalid visits"
