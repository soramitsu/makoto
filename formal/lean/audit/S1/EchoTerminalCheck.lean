import EchoTerminalDecoded

/-! Compute the byte predicate with one canonical decode. Equivalence to
    the original verification pipeline is by definitional reduction after
    sharing the decoder, so the checked release still uses every gate. -/
namespace Makoto.S1.HostLive.StaticFlow.Worker.Joint.Single
open Schema Raw Full Goal
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

def checks (p : Schema.Program) : Bool :=
  let loop := SendRows.acceptsLoop p 5 SendRows.echo
  let core := EchoTyped.check p && PortRows.entries p && loop && EchoStats.verify p
  let main := EchoMainRows.check p
  let bodies := core && (EchoProgram.shape p && main && EchoServeRows.verify p)
  let release := bodies && EchoDeclarations.verify p
  let boundaries := release && (main && p.fns[10]?.any EchoCounter.Accepted.accepts) &&
    (EchoLockStep.check p && EchoLock.Record.recognized p) && StatsRun.verify p
  let projected := release && (loop && p.fns[5]?.any (EchoSend.check p)) &&
    (Worker.check p && p.fns[7]?.any rounds)
  let work := boundaries && projected && EchoReceive.verify p && StatsTest.verify p && EchoClose.accepts p
  (EchoParent.verify p && work) && (Turn.recognize p && EchoExit.verify p) &&
    p.fns[10]?.any fun f => decide (f.locals.length = 50) && Listener.accepts p f

def complete (bs : List UInt8) := (EchoReceive.decode bs).any checks

theorem same (bs : List UInt8) : complete bs = verify bs := by
  simp only [complete,verify,EchoParent.combined,EchoParent.verifyBytes,Worker.together,
    EchoProgram.boundaries,EchoProgram.release,EchoProgram.functions,EchoProgram.verify,
    EchoTyped.verify,PortRows.entriesBytes,SendRows.loopBytes,EchoStats.verifyBytes,
    EchoDeclarations.verifyBytes,EchoCounter.Accepted.verify,EchoLockStep.verifyBytes,
    StatsRun.verifyBytes,Worker.verify,EchoSend.verify,EchoReceive.verifyBytes,
    StatsTest.verifyBytes,EchoClose.verify,Turn.verify,EchoExit.verifyBytes]
  rw [show WindowRows.decode bs = EchoReceive.decode bs from rfl,
    show Subset.readCore bs = EchoReceive.decode bs from rfl,
    show EchoModel.decode bs = EchoReceive.decode bs from rfl,
    show EchoLock.decode bs = EchoReceive.decode bs from rfl]
  cases EchoReceive.decode bs <;> rfl

theorem checked {bs : List UInt8} (ok : complete bs = true) : verify bs = true :=
  (same bs).symm.trans ok

#print axioms same
end Makoto.S1.HostLive.StaticFlow.Worker.Joint.Single
