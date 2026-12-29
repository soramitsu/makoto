import DataCallCapacityLimits

/-! Exercise the guarded push through the serialized caller. The oracle
    predicts the path, tick count, returned value and every local from
    the input dimensions, independently of the execution functions. -/
open Makoto.S1 Schema Raw Full Calls Calls.Separation Calls.Separation.Generic
set_option autoImplicit false

private def failCheck {α : Type} (msg : String) : IO α := throw (IO.userError msg)

private def serialized (p : Program) : List UInt8 :=
  match Windows.CoreBytes.encode 256 (Schema.encode p) with
  | some (n,x) => Goal.Cert.Steps.unpack n x
  | none => []

private def published (f : Func) (op : HeapOp) : Bool :=
  match Heap.Contracts.record (.Int .U8) "u8" op with
  | none => false
  | some g => match Windows.CoreBytes.encode 256 f.json, Windows.CoreBytes.encode 256 g.json with
    | some left, some right => left == right
    | _, _ => false

private def baseline : IO Program := do
  let bytes := Capacity.wire
  let some p := decodeAt 256 bytes | failCheck "capacity caller did not decode"
  let [readCap,push,_] := p.fns | failCheck "unexpected function list"
  unless bytes.length == 5165 && serialized p == bytes && accepts places p &&
      published readCap .VecCapacity && published push .VecPush do
    failCheck "unexpected canonical caller or heap records"
  return p

/-- Fuel exhaustion is checked *before* charging the next tick. At
    equality that distinction is observable in the reported count. -/
private def agrees (id : Option Nat) (cap : Nat) (xs : List Value) (x : Value)
    (b : Budget) (fuel : Nat) (r : Calls.Result) : Bool :=
  let room := decide (xs.length < cap)
  let cost := if room then 6 else 5
  let pc := min b.steps fuel
  match r with
  | .rejected .limit site ticks =>
    if b.depth == 0 then site == 0 && ticks == 0
    else pc < cost && site == (if pc == 4 && !room then 6 else pc) &&
      ticks == min fuel (b.steps+1)
  | .rejected .. => false
  | .success out =>
    let locals := fun (i : Nat) =>
      let data := if i ≥ 4 && room then xs ++ [x] else xs
      [Value.node (.vec id cap) data, x, size xs.length,
        if i > 0 then size cap else empty, if i > 1 then bit room else empty]
    let intact := fun (i : Nat) (s : Calls.State) =>
      s.saved.isEmpty && s.live.store.retired.isEmpty && s.live.store.locals == locals i
    b.depth > 0 && pc ≥ cost && out.state.ticks == cost && out.value == bit room &&
      out.choices.length == cost && out.choices[3]?.map (·.condition) == some room &&
      intact cost out.memory && out.history.length == cost &&
      out.history.zipIdx.all fun (s,i) => intact i s

private def sweep (p : Program) : IO Unit := do
  let mut pushed := 0
  let mut kept := 0
  let mut limits := 0
  let mut paths := 0
  for len in [0,1,2,3,8,17] do
    let xs := (List.range len).map fun i => octet (UInt8.ofNat (i*37 + len))
    for cap in [len,len+1,2^64-1] do
      let id := if cap == 0 then none else some (len*7)
      for x in [octet 0,octet 255] do
        let args := [Value.node (.vec id cap) xs,x]
        -- Repeat the byte entry at the exact success boundary. Share its
        -- decoded program across the larger budget cross product below.
        let cost := if len < cap then 6 else 5
        let exact : Budget := ⟨cost,1⟩
        unless agrees id cap xs x exact cost (Calls.entryAt 256 Capacity.wire 2 args exact cost) do
          failCheck s!"byte entry failed at length {len}, capacity {cap}"
        paths := paths+1
        for depth in [0,1,3] do
          for steps in [0,1,2,3,4,5,6,8] do
            let b : Budget := ⟨steps,depth⟩
            for fuel in [0,1,2,3,4,5,6,9] do
              let r := Calls.enter p 2 args b fuel
              unless agrees id cap xs x b fuel r do
                failCheck s!"length {len}, capacity {cap}, depth {depth}, steps {steps}, fuel {fuel}"
              match r with
              | .rejected .. => limits := limits+1
              | .success _ =>
                if len < cap then pushed := pushed+1 else kept := kept+1
  IO.println s!"Capacity caller passed {paths} byte entries, {pushed} pushes, {kept} full returns, {limits} limits."

/-- Require every source edit to survive serialization and decoding. -/
private def edited (p : Program) : IO Program := do
  let bs := serialized p
  let some q := decodeAt 256 bs | failCheck "edited caller did not decode"
  unless bs != Capacity.wire && serialized q == bs do failCheck "lost or noncanonical edit"
  return q

private def controls (p : Program) : IO Unit := do
  let bytes := Capacity.wire
  let full := [Value.node (.vec (some 1) 1) [octet 1],octet 255]
  let mut decodeFailures := 0
  for (k,bs) in [(256,bytes.dropLast),(256,bytes ++ [0]),(1,bytes)] do
    unless (decodeAt k bs).isNone do failCheck "malformed or underfunded decode"
    let .rejected .invalid 0 0 := Calls.entryAt k bs 2 full ⟨6,1⟩ 6
      | failCheck "bad decode reached execution"
    decodeFailures := decodeFailures+1
  let [readCap,push,f] := p.fns | failCheck "missing heap declarations"
  let [pre] := push.requires | failCheck "expected one push requirement"
  let .Binary .Lt x y := pre.prop.kind | failCheck "expected strict push bound"
  let weak := { pre with prop := { pre.prop with kind := .Binary .Le x y } }
  -- Static shape checking alone does not authenticate published clauses.
  -- Compare the decoded records independently with the heap registry.
  let mut mismatches := 0
  for clauses in [[],[pre,pre],[weak]] do
    let q ← edited { p with fns := [readCap,{push with requires := clauses},f] }
    let some g := q.fns[1]? | failCheck "missing push"
    if published g .VecPush then failCheck "push record edit"
    mismatches := mismatches+1
  let q ← edited { p with fns := [{readCap with ensures := []},push,f] }
  let some g := q.fns[0]? | failCheck "missing capacity query"
  if published g .VecCapacity then failCheck "capacity record edit"
  mismatches := mismatches+1

  let some [lenStmt,capStmt,cmpStmt,ifStmt] := f.body | failCheck "expected capacity test"
  let .If cond [invoke,ret] keep := ifStmt.kind | failCheck "expected push branch"
  let caller := fun (block : Block) =>
    { p with fns := [readCap,push,{f with body := some block}] }
  let mut refused := 0
  let dst := Exchange.dst
  for (callee,args) in [(0,Capacity.args),(3,Capacity.args),(1,[.Mut dst]),
      (1,[.Shared dst,.Value (.Copy 1)]),(1,[.Mut dst,.Value (.Copy 2)])] do
    let bad := {invoke with kind := .Call none (.Fn callee) args []}
    let arm := {ifStmt with kind := .If cond [bad,ret] keep}
    let q ← edited (caller [lenStmt,capStmt,cmpStmt,arm])
    if accepts places q then failCheck s!"bad push call {refused} passed static checks"
    refused := refused+1

  -- Both edits are well-typed but force the push on a full vector.
  let le := {cmpStmt with kind := .Let 4 (.Binary .Le (.Copy 2) (.Copy 3))}
  let swap := {ifStmt with kind := .If cond keep [invoke,ret]}
  let mut unsafeGuards := 0
  for (guard,arm) in [(le,ifStmt),(cmpStmt,swap)] do
    let q ← edited (caller [lenStmt,capStmt,guard,arm])
    unless accepts places q do failCheck "guard edit ceased to be well typed"
    let .rejected .invalid 4 5 := Calls.enter q 2 full ⟨6,1⟩ 6
      | failCheck "expected rejection at the attempted push on a full vector"
    unsafeGuards := unsafeGuards+1
  IO.println s!"Capacity controls caught {decodeFailures} decode failures, {mismatches} record mismatches, \
    {refused} bad calls, {unsafeGuards} invalid branches."

def main : IO Unit := do
  let p ← baseline
  sweep p
  controls p
