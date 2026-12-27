import EchoTurnReady
import EchoHandoffExit

/-! For the given positive batch execute the receive and all inner
    visits with its exact sender outcomes. Restore the outer invariant
    and derive the request read back from the final store. -/
namespace Makoto.S1.HostLive.StaticFlow.Worker.Turn
open Schema Raw Full Goal
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {s t mid : Store} {m : Calls.State} {obs : Machine.Obs}
    {fd parent : Int} {n u fuel : Nat} {xs : List Int} {b : Budget} {base : Meaning}
    {w z : IOState obs} {out : EchoBuffer.Result (IOState obs)}

variable {d : Code}

structure Cycle (d : Code) (p : Schema.Program) (m : Calls.State) (fd parent : Int)
    (base : Meaning) (b : Budget) (fuel : Nat) (s : Store) (n : Nat)
    (w : IOState obs) (xs : List Int) (u : Nat) (out : EchoBuffer.Result (IOState obs))
    (t mid : Store) : Prop where
  receive : EchoReceive.Trace p (EchoStart.roundOps d.body.loop.breakSpan u ++ EchoHandoff.path d.span)
    ⟨Machine.put m (EchoStart.guarded s n),w.world,w.tape⟩
    ⟨Machine.put m t,(after w fd xs u).world,(after w fd xs u).tape⟩
  started : EchoHandoff.Opened s t fd (EchoReceive.bytes xs) u (n+1) (reply w fd xs u)
  batch : Batch p fd w xs u m.input (Writes p d.sender fd base obs m.input b fuel) out
  iterations : Inner.Steps p d.frame d.sender d.shift m d.head d.j d.l fd base b fuel t
    (after w fd xs u) (bytesAfter fd xs u (reply w fd xs u))
    (u+(reply w fd xs u).status.toNat) 0 mid out
  ended : Inner.Ends t mid out.buffer out.used (0+out.sent.length) out.stop
  ready : Ready d mid fd parent out.buffer out.used (n+1)
  counts : Posting.Counts mid (record w fd xs u out)
  lock : Posting.Publishes p d.fn d.point d.stmt ⟨d.point.loop.body,17⟩ mid (record w fd xs u out)

theorem Site.cycle (site : Site p d) (active : m.live.fid = 7) (views : m.live.views = [])
    (room : 0 < m.room) (ready : Ready d s fd parent xs u n)
    (left : n < 1000000) (space : u < 4096)
    (run : Batch p fd w xs u m.input (Writes p d.sender fd base obs m.input b fuel) out) :
    ∃ t mid, Cycle d p m fd parent base b fuel s n w xs u out t mid := by
  obtain ⟨_,_,t,receive,entered,vacant,_,_,tickets⟩ := site.bridge.roundClear active views
    ready.round (Nat.lt_trans (by decide) ready.width) left space w.world w.tape run.positive
  have ctx : Inner.Context p d.fn d.frame d.sender d.shift m d.head d.j d.l :=
    ⟨site.drain.head,site.drain.write,site.drain.report,active,views,room⟩
  obtain ⟨mid,trace,ending⟩ := Inner.follow ctx run.calls entered.start
  have keep := trace.preserves ctx.caller site.ranges
  have typed := keep.typed (tickets ready.types)
  have counts := Posting.counted entered run ending
  have safe := run.calls.safe run.read.ready
  have data := safe.ready
  have change := EchoReceive.integers_bytes data.bytes
  have old := fun i (lt : i < 4) => (ending.before i (by omega) (by omega) (by omega)).trans
    (entered.args i lt)
  have back : EchoStart.Round mid fd (EchoReceive.bytes out.buffer) out.used (n+1) := by
    refine ⟨⟨ending.toSlots.toFree,(old 0 (by decide)).trans ready.round.socket,ready.round.signed,
      ?_,ending.used,?_,?_,(site.ticket typed).1⟩,
      (ending.before 6 (by decide) (by decide) (by decide)).trans entered.rounds,entered.bound⟩
    · rw [encoded,change,ending.array]
    · rw [change]; exact data
    · unfold available
      rw [keep.receive]
      exact vacant
  refine ⟨_,_,receive,entered,run,trace,ending,⟨back,data,(old 3 (by decide)).trans ready.saved,
    ?_,?_,typed⟩,counts,counts.publish site.exit⟩
  · rw [keep.width,entered.width]
    exact ready.width
  · unfold available
    rw [keep.close,site.bridge.round33 receive]
    exact ready.vacant

#print axioms Site.cycle
end Makoto.S1.HostLive.StaticFlow.Worker.Turn
