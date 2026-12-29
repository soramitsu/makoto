import HostHeapCountPackage

/-! Compare the closed symbolic bounds to the ordinary interpreter.
    These runs test both sides of each cutoff independently. The
    package proof itself has no enumeration of the input or replies. -/
open Makoto.S1 Schema Raw Full HostReserve.VC.Count
set_option autoImplicit false
set_option maxRecDepth 8192

private def failCase {α : Type} (s : String) : IO α := throw (IO.userError s)
private def obs : HostBox.Obs := fun _ _ => []
private def requestAt (i n t d steps mask : Nat) : HostBox.Request obs :=
  ⟨i,[num n],⟨t,d⟩,steps,(fun j => mask.testBit (j-23)),23,
    (fun _ x => Host.fallback obs x.call x.initial),Effects.World.finite [some 12],fun _ => some 71⟩

private def exercise (p : Schema.Program) (i n mask : Nat) : IO Nat := do
  let ticks := (budget n).steps
  let moves := fuel n
  let grants := ((List.range n).filter fun k => mask.testBit k).length
  let mut count := 0
  for d in [0,1,2] do
    for t in [ticks-1,ticks,ticks+1] do
      for amount in [moves-1,moves,moves+1] do
        let ready := 0 < d && ticks ≤ t && moves ≤ amount
        match HostReserve.enter p (requestAt i n t d amount mask) with
        | .success out =>
          let ids := Calls.engine.books out.memory.host.calls
          unless ready && out.state.ticks == ticks && out.history.length == moves &&
              out.memory.next == 23+n && ids.mergeSort == List.range' 1 grants &&
              out.memory.host.calls.live.store.retired == (List.range' 1 grants).reverse &&
              out.memory.host.calls.input 0 == some 71 && out.memory.host.world.input 0 == some 12 &&
              out.value.kind == .number 0 .Usize do
            failCase s!"unexpected completion {n}/{mask}/{d}/{t}/{amount}"
        | .rejected .limit .. =>
          if ready then failCase s!"unexpected limit {n}/{mask}/{d}/{t}/{amount}"
        | .rejected .. => failCase s!"unexpected fault {n}/{mask}/{d}/{t}/{amount}"
        count := count+1
  return count

private def edits (p : Schema.Program) (i : Nat) (f : Func) (h : Header) : IO Nat := do
  let [a,w,z] := h.code | failCase "code"
  let [head] := h.head | failCase "guard"
  let [alloc,drop,sub,write] := h.body | failCase "body"
  let loop := fun hd o xs => [a,{w with kind := .While hd o h.inv h.dec xs h.unroll},z]
  let inside := fun xs => loop h.head (.Copy 2) xs
  let changed := [
    [{a with kind := .Let 1 (.Use (.Copy 1))},w,z],
    loop [{head with kind := .Let 2 (.Binary .Ge (.Copy 1) (.Const (.Int "0" .Usize)))}]
      (.Copy 2) h.body,
    loop h.head (.Copy 1) h.body,
    inside [{alloc with kind := request i},drop,sub,write],
    inside [alloc,{drop with kind := .Drop ⟨1,[]⟩},sub,write],
    inside [alloc,drop,{sub with kind := .Let 4 (.Binary .Sub (.Copy 1) (.Const (.Int "0" .Usize)))},write],
    inside [alloc,drop,sub,{write with kind := .Assign ⟨1,[]⟩ (.Copy 1)}],
    [a,w,{z with kind := .Return (some (.Copy 0))}],
    [a,w], [a,w,z,z]]
  let x::y::tail := f.locals | failCase "locals"
  let [claim] := f.ensures | failCase "contract"
  let bad := {claim with prop := ⟨.Bool false,.Bool,claim.span⟩}
  let declarations := [
    {f with locals := x::{y with isMutable := false}::tail},
    {f with ret := .Int .U8},
    {f with params := [⟨0,.Ref⟩]},
    {f with ensures := [bad]}]
  let mut count := 0
  for g in declarations ++ (changed.map fun code => {f with body := some code}) do
    let q := {p with fns := p.fns.set i g}
    if row q 2 ⟨1,1⟩ g i then failCase s!"accepted change {count}"
    count := count+1
  let some builtin := p.fns[h.primitive]? | failCase "primitive"
  let q := {p with fns := p.fns.set h.primitive {builtin with body := some []}}
  if row q 2 ⟨1,1⟩ f i then failCase "accepted changed builtin"
  return count+1

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected countbox Core"
  let bs := (← IO.FS.readBinFile path).data.toList
  let some p := verify bs 2 ⟨1,1⟩ | failCase "package"
  let some (f,i) := p.fns.zipIdx.find? (fun (f,_) => f.name.name == "drain") | failCase "countdown"
  let some h := check p f | failCase "loop layout"
  let mut checks := 0
  let mut streams := 0
  for n in [0,1,2,3,4,17] do
    let masks := if n == 17 then [0,87381,131071] else List.range (2^n)
    for mask in masks do
      checks := checks + (← exercise p i n mask)
      streams := streams+1
  let largest : Nat := 2^64-1
  for mask in [0,1] do
    match HostReserve.enter p (requestAt i largest 10 1 12 mask) with
    | .rejected .limit .. => pure ()
    | _ => failCase "maximum counter"
  let mutations ← edits p i f h
  unless streams == 34 && checks == 918 && mutations == 15 &&
      (HostReserve.VC.Bounded.verify bs 64 ⟨100,3⟩).isNone &&
      (verify (bs ++ [0]) 2 ⟨1,1⟩).isNone && (verify bs.tail 2 ⟨1,1⟩).isNone do
    failCase s!"controls {streams}/{checks}/{mutations}"
  IO.println "Allocation countdown, 34 streams, 918 budget checks, usize limit, 15 edits, bounded checker and 2 byte controls"
