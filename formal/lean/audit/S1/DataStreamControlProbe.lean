import DataStreamCounterexample

/-! Drive each early return and the all-EOF fallback. Check both
    byte engines, the first unconsumed input, and which obligation
    fails for a mistaken copy in the middle of the tree. -/
open Makoto.S1 Schema Raw Full Calls Series
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged
open Series.Demo (reader bytes location)
open Series.Control (readerTree testByte ret fallback)
open Series.Source (withPost cmp tag integer alwaysSome)
set_option autoImplicit false
set_option maxRecDepth 65536

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Reader control " ++ msg))

private def obs : HostBox.Obs := fun _ _ => []

private def request (input : Oracle) (b : Budget) (n : Nat) : HostBox.Request obs :=
  ⟨1,[],b,n,(fun _ => true),73,
    fun _ a => Host.fallback obs a.call a.initial,
    ⟨fun _ => some 41,6,[70],[2],[.time]⟩,input⟩

private def trial (bs : List UInt8) (n first : Nat) : IO Unit := do
  let byte := UInt8.ofNat (first*23)
  let input : Oracle := fun i =>
    if i < first then none else if i == first then some byte else some (UInt8.ofNat (i+20))
  let used := min n (first+1)
  let answer := byteValue (some (if first < n then byte else 255))
  let b : Budget := ⟨6*n+10,1⟩
  let fuel := 10*b.steps+4
  let .success plain := streamedEntry bs 1 [] b fuel input | bad "ordinary"
  let .success host := HostReserve.entry bs (request input b fuel) | bad "allocator"
  unless plain.value == answer && host.value == answer &&
      plain.state.ticks == host.state.ticks && host.memory.next == 73 do bad "wrong return"
  for i in [:3] do
    unless plain.memory.input i == input (i+used) &&
      host.memory.host.calls.input i == input (i+used) do bad "wrong read count"

private def exercise (n : Nat) : IO Unit := do
  let bs := bytes (readerTree n true) 1024
  let some (_,i,t) := Control.total bs | bad s!"rejected {n} levels"
  unless i == 1 && (published t).length == n+1 &&
    (published t).all (fun g => !Source.solved g) &&
    (Series.verify bs).isNone do bad "branch duties"
  for first in [:n+1] do trial bs n first
  let input : Oracle := fun _ => none
  for (b,k) in [(Budget.mk 32 0,128),(Budget.mk 1 1,128),(Budget.mk 32 2,1)] do
    let .rejected .limit site ticks := streamedEntry bs 1 [] b k input | bad "ordinary budget"
    let .rejected .limit other count := HostReserve.entry bs (request input b k) |
      bad "allocator budget"
    unless site == other && ticks == count do bad "different refusal"
  let changed := bytes (readerTree n false) 1024
  let some (_,xs) := Control.answers changed | bad "failed to generate without default"
  unless xs == List.replicate n true ++ [false] && (Control.verify changed).isNone do
    bad "missed default"
  let .success out := streamedEntry changed 1 [] ⟨6*n+10,1⟩ (60*n+104) input |
    bad "missing counterexample"
  unless out.value == byteValue none do bad "EOF counterexample"

private def variants : IO Unit := do
  let emit := fun (code : Block) e => bytes (withPost {reader 3 [] 0 with body := some code} e)
  let again := [Demo.call 3 1,⟨.Switch (.Copy 1)
    [⟨.Some none,[ret 5 0]⟩,⟨.None,fallback 6 2⟩],4,location⟩]
  let mixed := emit (testByte 0 0 again) alwaysSome
  let some (_,checks) := Control.answers mixed | bad "failed to generate mistaken copy"
  unless checks == [true,false,true] && (Control.verify mixed).isNone do bad "wrong branch"
  let negative := cmp .Eq tag (integer "0")
  let cases := fun (arms : List SwitchArm) =>
    [Demo.call 0 0,⟨.Switch (.Copy 0) arms,1,location⟩]
  let clears : Block := [⟨.Let 1 .None,2,location⟩,ret 3 1]
  let flipped := emit (cases [⟨.None,[ret 4 0]⟩,⟨.Some none,clears⟩]) negative
  unless (Control.verify flipped).isSome && (Control.total flipped).isNone do
    bad "negative tag or wrong contract"
  let dup := emit (cases [⟨.Some none,[ret 2 0]⟩,⟨.Some none,[ret 3 0]⟩]) alwaysSome
  let missing := emit (testByte 0 0 [ret 3 9]) alwaysSome
  for bs in [dup,missing,flipped.dropLast,flipped ++ [0]] do
    unless (Control.inspect bs).isNone && (Control.total bs).isNone do bad "malformed branch"

def main : IO Unit := do
  variants
  for n in [1,2,5,9] do exercise n
  IO.println "Verified conditional readers on both engines, including early returns, EOF defaults and budget cuts. Refused missing defaults, a wrong-arm copy and malformed Core."
