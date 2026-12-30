import HostTypedClockPrefixEntry

/-! Exhaust each resource independently on the unmodified Files Core.
    Compare the allocating driver refusal with both scheduled cursors
    at every cut. Sleep status controls exercise the first conflict. -/
open Makoto.S1 Schema Cooperative Network Raw.Full
open Makoto.S1.Cooperative.Network.Typed.Clock
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

private def fail {α : Type} (msg : String) : IO α := throw (IO.userError msg)
private def obs : HostBox.Obs := fun _ _ => []
private def codes : Codes Raw.Full.Value := ⟨number 0 .I64,bit true,bit false⟩
private def seed : Seed := 197

private def request (status : Int) : HostBox.Request obs :=
  let replies : List Host.Reply :=
    [⟨4,[65,0,67,255]⟩,⟨4,[69,78,86,10]⟩,⟨12345,[]⟩,⟨90,[]⟩,⟨status,[]⟩,⟨95,[]⟩,
     ⟨23,[]⟩,⟨1,[]⟩,⟨1,[37]⟩,⟨0,[]⟩,⟨319,[]⟩]
  let tape : HostLive.Machine.Tape obs := fun i site =>
    let r := replies[i]?.getD ⟨-4094,[]⟩
    if ok : Host.Admitted obs site.call site.initial r then ⟨r,ok⟩
    else Host.fallback obs site.call site.initial
  ⟨7,[],⟨68,3⟩,78,fun _ => false,19,tape,Effects.World.finite [some 51],Calls.noInput⟩

private def turns (p : Program) (a : HostBox.Request obs) : IO (List Prefix.Turn) := do
  let .success out := HostReserve.enter p a | fail "full allocating run"
  let some rs := transcript p a out | fail "typed transcript"
  unless rs.length == out.choices.length && out.choices.length == a.fuel &&
      a.budget.steps == out.state.ticks do fail "wrong baseline limits"
  return rs.zip out.choices

private def refused (p : Program) (a : HostBox.Request obs) : IO (Nat × Nat) := do
  let .rejected .limit site ticks := HostReserve.enter p a | fail "expected limit"
  unless (launch Raw.machine p a codes seed).isNone && (launch Raw.source p a codes seed).isNone do
    fail "short resources returned a result"
  return (site,ticks)

private def readingsOK {C : Type} (s : Network.System C Raw.Full.Value) : Bool :=
  let x := s.pool
  x.seed == seed && x.current.id == 1 && x.current.wait == .ready && x.rest.isEmpty &&
  match x.log with
  | [] => x.now == 0
  | [(1,.data first)] => x.now == 90 && first == number 90 .I64
  | [(1,.data wake),(1,.data first)] => x.now == 95 && first == number 90 .I64 && wake == codes.ok
  | [(1,.data next),(1,.data wake),(1,.data first)] =>
    x.now == 95 && first == number 90 .I64 && wake == codes.ok && next == number 95 .I64
  | _ => false

private def fuelCut {C : Type} (cur : Raw.Cursor C) (p : Program) (a : HostBox.Request obs)
    (xs : List Prefix.Turn) (site ticks : Nat) : IO Unit := do
  let y := Network.run cur p a.budget codes (initial cur p a.fid seed) (Prefix.responses unit xs)
  let .live := y.pool.stop | fail "cut was terminal"
  let some q := y.stack 1 | fail "lost stack"
  let some t := forecast codes {} (xs.map Prod.fst) | fail "wrong sleep conflict"
  unless readingsOK y && t.now == y.pool.now && t.log.length == y.pool.log.length &&
      place cur q.live.stack == site && q.ticks == ticks && y.pool.spent == ticks do
    fail s!"wrong driver cut {a.fuel}/{site}/{ticks}"

private def charged {C : Type} (cur : Raw.Cursor C) (p : Program) (a : HostBox.Request obs)
    (xs : List Prefix.Turn) (site ticks : Nat) (expected : Raw.Trap) : IO Unit := do
  let mut s : Network.System C Raw.Full.Value := initial cur p a.fid seed
  for r in Prefix.responses unit xs do
    let some q := s.stack 1 | fail "lost stack"
    let y := Network.tick cur p a.budget codes s r
    match y.pool.stop with
    | .live => s := y
    | .fault why =>
      let z := Network.tick cur p a.budget codes s (Typed.encode unit {})
      let .fault same := z.pool.stop | fail "default advice did not fault"
      unless same == why && why == expected && y.pool.spent == ticks && z.pool.spent == ticks &&
          place cur q.live.stack == site && ticks == q.ticks+1 &&
          readingsOK s && readingsOK y && readingsOK z &&
          y.pool.log.length == s.pool.log.length && z.pool.log.length == s.pool.log.length do
        fail s!"wrong scheduler trap {site}/{ticks}"
      if why == .depth then
        unless q.saved.length+1 == a.budget.depth do fail "depth mismatch"
      else
        unless ticks == a.budget.steps+1 do fail "step mismatch"
      return
    | _ => fail "resource error hidden by return"
  fail "expected a scheduler trap"

private def conflict (p : Program) : IO Unit := do
  let a := {request (-22) with budget := ⟨32,1⟩,fuel := 36}
  let xs ← turns p a
  let some j := xs.findIdx? (fun x => match x.1 with | .sleep true 5 (-22) => true | _ => false) |
    fail "failed sleep missing"
  unless j+1 < xs.length do fail "no live path past refusal"
  let .rejected .limit .. := HostReserve.enter p {a with fuel := j+1} |
    fail "budget after incompatible sleep"
  let (site,ticks) ← refused p {a with fuel := j}
  let pre := xs.take j
  fuelCut Raw.machine p {a with fuel := j} pre site ticks
  fuelCut Raw.source p {a with fuel := j} pre site ticks
  unless (forecast codes {} ((xs.take (j+1)).map Prod.fst)).isNone &&
      (forecast codes {} (xs.map Prod.fst)).isNone &&
      (forecast {codes with ok := number (-22) .I64} {} (xs.map Prod.fst)).isSome do
    fail "missed incompatible tape"

def main (args : List String) : IO Unit := do
  let root::_ := args | fail "provide Windows Core directory"
  let bs := (← IO.FS.readBinFile (System.FilePath.mk root / "files.json")).data.toList
  let some p := Raw.decodeAll bs | fail "Files decode"
  unless p.package == "files" && p.entry == some 7 do fail "Files identity"
  let a := request 0
  let xs ← turns p a
  unless (forecast {codes with ok := number 0 .U8} {} (xs.map Prod.fst)).isNone do
    fail "wake width ignored"
  for k in [:78] do
    let short := {a with fuel := k}
    let (site,ticks) ← refused p short
    fuelCut Raw.machine p short (xs.take k) site ticks
    fuelCut Raw.source p short (xs.take k) site ticks
  for k in [:70] do
    let short := {a with budget := if k < 68 then ⟨k,3⟩ else ⟨68,k-67⟩}
    let why := if k < 68 then Raw.Trap.steps else .depth
    let (site,ticks) ← refused p short
    charged Raw.machine p short xs site ticks why
    charged Raw.source p short xs site ticks why
  let zero := {a with budget := ⟨68,0⟩}
  unless (← refused p zero) == (0,0) do fail "boot depth refusal"
  for short in [zero,{a with fuel := 77},{a with budget := ⟨67,3⟩},{a with budget := ⟨68,2⟩}] do
    let .rejected .limit site ticks := HostReserve.entry bs short | fail "byte refusal"
    unless (← refused p short) == (site,ticks) do fail "byte site or tick mismatch"
  let .rejected .invalid .. := HostReserve.entry bs.dropLast zero | fail "malformed bytes"
  conflict p
  IO.println "Files prefix replay matched 78 fuel cuts and 70 charged traps on both cursors."
  IO.println "Boot depth, byte entry, truncation and first incompatible wake controls passed."
