import DataStreamRangeCounter
import DataStreamContracts

/-! Repeatedly read a byte, skip missing and non-digit responses,
    and subtract the decimal zero byte after checking both bounds.
    Exercise positive and negative tests of the same interval. -/
namespace Makoto.S1.Raw.Full.Calls.Series.Control.Ranges
open Schema Goal HostLive
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage (Drivers)
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5100000
namespace DigitProbe

open Demo (reader location bytes)
open Source (integer cmp withPost)

def byte : Schema.Ty := .Int .U8
def result : Schema.Spec := ⟨.Lift ⟨.Result,byte,location⟩,.MathInt,location⟩
def promise := cmp .And (cmp .Le (integer "0") result) (cmp .Le result (integer "9"))

def readAt (j : Nat) (lo hi offset : String) (inverse : Bool) : Block :=
  let k := 5*j
  let i := 8*j
  let yes : Block :=
    [⟨.Let (k+4) (.Binary .Sub (.Copy (k+1)) (.Const (.Int offset .U8))),i+6,location⟩,
     ⟨.Return (some (.Copy (k+4))),i+7,location⟩]
  let high : Block :=
    [⟨.Let (k+3) (.Binary (if inverse then .Gt else .Le) (.Copy (k+1)) (.Const (.Int hi .U8))),i+4,location⟩,
     ⟨.If (.Copy (k+3)) (if inverse then [] else yes) (if inverse then yes else []),i+5,location⟩]
  let present : Block :=
    [⟨.Let (k+2) (.Binary (if inverse then .Lt else .Ge) (.Copy (k+1)) (.Const (.Int lo .U8))),i+2,location⟩,
     ⟨.If (.Copy (k+2)) (if inverse then [] else high) (if inverse then high else []),i+3,location⟩]
  [Demo.call i k,
   ⟨.Switch (.Copy k) [⟨.Some (some (k+1)),present⟩,⟨.None,[]⟩],i+1,location⟩]

def digits (n : Nat) (lo hi offset fallback : String) (inverse : Bool) : Schema.Program :=
  let slots := (List.range n).flatMap fun _ => [byteType,byte,.Bool,.Bool,byte]
  let locals := slots.zipIdx.map fun x => LocalDecl.mk (.Temp x.2) x.1 false false location
  let code := (List.range n).flatMap fun j => readAt j lo hi offset inverse
  let last : Stmt := ⟨.Return (some (.Const (.Int fallback .U8))),8*n,location⟩
  withPost {reader 0 [] 0 with locals,ret := byte,body := some (code ++ [last])} promise

private def failCase {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Digit reader " ++ msg))

private def obs : HostBox.Obs := fun _ _ => []

private def request (input : Oracle) (b : Budget) (n : Nat) : HostBox.Request obs :=
  ⟨1,[],b,n,(fun _ => true),73,
    fun _ a => Host.fallback obs a.call a.initial,
    ⟨fun _ => some 41,6,[70],[2],[.time]⟩,input⟩

def tape (first : Nat) (digit : UInt8) : Oracle := fun i =>
  if i < first then
    if i % 3 == 0 then none else if i % 3 == 1 then some 47 else some 58
  else if i == first then some digit else some (UInt8.ofNat (i+80))

def trial (bs : List UInt8) (n first : Nat) (digit : UInt8) : IO Unit := do
  let input := tape first digit
  let used := min n (first+1)
  let expected := Full.number (if first < n then (digit.toNat : Int)-48 else 0) .U8
  let b : Budget := ⟨8*n+1,1⟩
  let fuel := 10*b.steps+4
  let .success plain := streamedEntry bs 1 [] b fuel input | failCase "ordinary"
  let .success host := HostReserve.entry bs (request input b fuel) | failCase "allocator"
  unless plain.value == expected && host.value == expected &&
      plain.state.ticks == host.state.ticks && host.memory.next == 73 do failCase "wrong return"
  for i in [:3] do
    unless plain.memory.input i == input (i+used) &&
        host.memory.host.calls.input i == input (i+used) do failCase "wrong unread suffix"

def exercise (n : Nat) (inverse : Bool) : IO Unit := do
  let bs := bytes (digits n "48" "57" "48" "0" inverse) 1024
  let some (_,i,t) := total bs 2 .U8 0 9 | failCase s!"rejected {n} reads, reversed {inverse}"
  let claims := published t
  let earlier := (List.range n).flatMap fun _ => [true,false]
  unless i == 1 && claims.length == 2*n+1 && claims.map (solves 1) == earlier ++ [true] &&
      claims.map Control.proves == List.replicate (2*n) false ++ [true] &&
      (verify bs 0).isNone && (verify bs 1).isNone &&
      (total bs 2 .U8 1 9).isNone && (total bs 2 .I8 0 9).isNone do
    failCase "missing overflow or postcondition, budget, width or contract"
  for first in [:n+1] do trial bs n first (if first % 2 == 0 then 48 else 57)
  trial bs n (n-1) 53
  let input := tape n 52
  for (b,k) in [(Budget.mk (8*n+1) 0,128),(Budget.mk 1 1,128),(Budget.mk (8*n+1) 2,1)] do
    let .rejected .limit site ticks := streamedEntry bs 1 [] b k input | failCase "ordinary budget"
    let .rejected .limit other cost2 := HostReserve.entry bs (request input b k) |
      failCase "allocator budget"
    unless site == other && ticks == cost2 &&
        (counterexample bs .U8 0 9 input b k).isNone do failCase "false counterexample"

def changed (lo hi offset fallback : String) (digit : UInt8) (skipped : Nat)
    (expected : List Bool) : IO Unit := do
  let bs := bytes (digits 2 lo hi offset fallback false) 1024
  let some (_,t) := Control.inspect bs | failCase "negative generator"
  let actual := (published t).map (solves 2)
  let input := tape skipped digit
  unless actual == expected && (verify bs 3).isNone &&
      (counterexample bs .U8 0 9 input ⟨17,1⟩ 174).isSome do failCase s!"bad control {actual}"

def exerciseAll : IO Unit := do
  for n in [1,2,5] do
    for inverse in [false,true] do exercise n inverse
  changed "47" "57" "48" "0" 47 1 [false,true,false,true,true]
  changed "48" "58" "48" "0" 58 1 [true,false,true,false,true]
  changed "48" "57" "47" "0" 57 1 [true,false,true,false,true]
  changed "48" "57" "48" "10" 48 3 [true,true,true,true,false]
  let bs := bytes (digits 2 "48" "57" "48" "0" false)
  for bad in [bs.dropLast,bs ++ [0]] do
    unless (verify bad 2).isNone &&
        (counterexample bad .U8 0 9 (tape 0 57) ⟨17,1⟩ 174).isNone do failCase "byte edit"
  IO.println "Six decoded readers, 28 paired runs and 18 paired limits."
  IO.println "Four regenerated packets refuted by execution. Two byte edits rejected."

end DigitProbe
end Makoto.S1.Raw.Full.Calls.Series.Control.Ranges

def main : IO Unit := Makoto.S1.Raw.Full.Calls.Series.Control.Ranges.DigitProbe.exerciseAll
