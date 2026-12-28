import EchoSharedEntry

open Makoto.S1 EchoShared SharedCells
set_option autoImplicit false
set_option maxRecDepth 8192

private def failCase {α : Type} (s : String) : IO α := throw (IO.userError s)

private def source (socket limit : Int) : LocalFrame := fun
  | 21 => some (Value.num .u64 limit)
  | 27 => some (Value.num .i64 socket)
  | _ => none

private def same (s t : LocalFrame) : Bool := (List.range 50).all fun i => samePayload (s i) (t i)

private def exercise (socket limit : Int) (n id : Nat) (first second : Bool) : IO Unit := do
  let o := fun i => if i == n then first else second
  let s := source socket limit
  let m := mutexHandle id
  let a := counter (id+1) 0
  let some (k,status,t) := build o n s m a | failCase "bad setup"
  unless k == n+1+first.toNat do failCase "wrong allocation cursor"
  if !(first && second) then
    unless status == some 2 && same t s do failCase "incomplete rollback"
    return
  unless status.isNone && same t (install s m a) do failCase "missing owner"
  let some (next,args,back) := cloneArgs t o k | failCase "bad spawn"
  unless next == k && sameFields args (values m a socket limit) && same t back do
    failCase "changed clone result, cursor or parent"
  let some (forwarded,u) := forward (child m a socket limit) | failCase "bad closure"
  unless sameFields forwarded args && (u 1).isNone && (u 2).isNone do failCase "unmoved argument"
  let some dropped := dropPlace back ⟨17,[]⟩ | failCase "missing counter"
  let some final := dropPlace dropped ⟨12,[]⟩ | failCase "missing mutex"
  unless same final s do failCase "failed cleanup"
  if (operand t (.copy 12)).isSome || (operand t (.copy 17)).isSome ||
      (cloneArgs (setSlot t 12 none) o k).isSome || (cloneArgs (setSlot t 17 none) o k).isSome ||
      (cloneArgs (setSlot t 31 (some .unit)) o k).isSome ||
      (cloneArgs (setSlot t 34 (some .unit)) o k).isSome ||
      (duplicate o k 12 12 t).isSome || (forward u).isSome then failCase "accepted invalid transfer"

def main (args : List String) : IO Unit := do
  let [path] := args | failCase "expected Echo Core"
  let bs := (← IO.FS.readBinFile path).data.toList
  unless verifyLoop bs do failCase "wrong Echo Core"
  for (socket,port) in [(-9223372036854775808,0),(0,1),(9223372036854775807,18446744073709551615)] do
    for (n,id) in [(0,1),(17,42)] do
      for first in [true,false] do
        for second in [true,false] do exercise socket port n id first second
  IO.println "echo: 24 value paths, 6 worker transfers and 48 invalid transfers refused"
