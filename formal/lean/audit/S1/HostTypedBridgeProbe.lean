import HostTypedBridgeFalse
import HostTypedBridgeReplay
import HostFilesRows

/-! An existing Windows caller and a previously unresolved caller.
    Keep false claims, missing leaves, exhausted checks and malformed
    wire input separate from actual execution. -/
open Makoto.S1 Raw Full Goal HostLive StaticFlow Dynamic Declared Split Plan
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open Fanout.Demo
set_option autoImplicit false
set_option maxRecDepth 65536

private def fail {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("by-value callee family " ++ msg))

private def obs : HostBox.Obs := fun _ _ => []
private def input : Calls.Oracle := fun i => some (UInt8.ofNat (9*i+27))
private def request (steps depth cursor : Nat) : HostBox.Request obs :=
  ⟨0,[],⟨steps,depth⟩,1024,(fun _ => true),cursor,
    fun _ z => Host.fallback obs z.call z.initial,
    ⟨fun _ => some 41,6,[70],[2],[.time]⟩,input⟩

private def trial (cursor : Nat) : IO Unit := do
  let .success out := HostReserve.entry core (request 100 4 cursor) | fail "allocator"
  unless out.value == Full.number 37 .U8 && out.state.ticks > 0 &&
      out.memory.next == cursor && out.memory.host.calls.input 0 == input 0 do fail "wrong value or input"
  if let .success _ := HostReserve.entry core (request 0 4 cursor) then fail "no steps"
  if let .success _ := HostReserve.entry core (request 100 1 cursor) then fail "no stack"

private def files (bs : List UInt8) : IO Unit := do
  let some p := Goal.Subset.readCore bs | fail "Files decode"
  let some clk := p.fns[15]? | fail "clock"
  unless FilesRows.verify p && Fanout.candidates p == [5] &&
      Fanout.accepts p 6 [5] 96 && !Fanout.accepts p 6 [] 96 &&
      Calls.Series.Demo.bytes (usingClock clk "37") == core do fail "Files"
  let some (_,t,ids) := Fanout.check bs 64 16 96 | fail "Files scan"
  unless ids.isEmpty && (published t).length == 16 do fail "Files packet"

def main (paths : List String) : IO Unit := do
  let [path] := paths | fail "expected Windows files Core path"
  files (← IO.FS.readBinFile path).data.toList
  let some (p,t,old) := Generated.Automatic.check core 64 16 | fail "base"
  let some (_,s,done) := Fanout.answer core 64 16 96 64 | fail "extended"
  unless core.length == 4217 && (published t).length == 5 && (published s).length == 5 &&
      old == [0] && done.isEmpty && Fanout.candidates p == [1,2] do fail "ledger"
  unless Fanout.residual p (fun _ => [1]) 96 old == [0] &&
      Fanout.residual p (fun _ => [2]) 96 old == [0] &&
      !Fanout.permitted p [1,2] 2 [.Value (byte "8"),.Value (byte "1")] &&
      Fanout.left p 0 old == [0] do fail "omitted call or exhausted scan"
  let bad := Calls.Series.Demo.bytes wrong
  let some (_,u,[]) := Fanout.check bad 64 16 96 | fail "changed caller"
  unless (published u).length == 5 && (Fanout.answer bad 64 16 96 64).isNone &&
      (Fanout.check (core ++ [0]) 64 16 96).isNone &&
      (Fanout.answer core 64 16 96 0).isNone do fail "bad postcondition, bytes or bound"
  for cursor in [0,1,777,1000000] do trial cursor
  IO.println "by-value callee family Files 6->5 and nested contracts, 4217 bytes, 5 claims, [0] to [], 4 cursors, bad postcondition, omitted branches, arity, budgets and malformed bytes checked"
