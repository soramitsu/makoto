import HostLockDetector

/-! Compare task, cell and switch diagnostics with concrete
    transitions, including live, missing and locked payloads. -/
open Makoto.S1 Schema Cooperative Network Registry.LockStack
set_option autoImplicit false
set_option maxRecDepth 8192

private def calls : List SyncOp :=
  [.TaskJoin,.TaskDetach,.TaskCancel,.TaskYield,.TaskPark,.TaskUnpark,.TaskCurrent,
   .TaskId,.RuntimeWorkers,.MutexNew,.MutexIntoInner,.AtomicNew,.AtomicLoad,
   .AtomicStore,.AtomicSwap,.AtomicCompareExchange,.AtomicFetchAddWrap,.AtomicIntoInner]

private def actions : List Op :=
  [.ordinary,.spawn 2,.steady,.sleep true,.sleep false,.enterLock] ++ calls.map Op.sync
private def marks : List Raw.Mark :=
  [.next,.loop,.enter,.call,.ret,.brk,.cont,.yield,.pop,.wait,.descend,.fail]
private def states : List Raw.Status := [.running,.switched,.returned,.abort .steps]

private def refused : Network.Terminal Nat → Bool
  | .invalid => true
  | _ => false

private def fixture (main : Bool) (held : List Nat) : Network.Pool Nat :=
  {current := {id := if main then 1 else 2}
   rest := [⟨{id := if main then 2 else 1},()⟩,⟨{id := 3,result := some 8},()⟩]
   next := 4
   locks := held
   newCell := 4
   cells := fun j => if j == 0 || j > 3 then none else
     some (if held.contains j then none else some 3)}

def main : IO Unit := do
  let mut bad := 0
  let mut good := 0
  for root in [true,false] do
    for held in [[],[2],[3,2],[1,3,2]] do
      let s := fixture root held
      for arg in [:5] do
        let msg : Network.Answer Nat := ⟨{},true,arg,3,9,Nat.add⟩
        for op in actions do
          for status in states do
            for mark in marks do
              let out := transit ⟨0,1,2⟩ s msg op status mark
              let expected := reject s arg op status mark
              unless expected == refused out.stop do throw (IO.userError "wrong diagnostic")
              if expected then bad := bad+1 else good := good+1
  unless good + bad == 46080 && bad > 0 && good > 0 do throw (IO.userError "coverage")
  IO.println s!"Checked {good+bad} transitions. {bad} refusals, {good} other outcomes."
