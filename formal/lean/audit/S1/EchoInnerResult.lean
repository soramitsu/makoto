import EchoInnerCall

/-! Invariants joining consecutive visits to the inner guard. -/
namespace Makoto.S1.HostLive.StaticFlow.Worker.Inner
open Schema Raw Full Goal EchoFrameCall
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f frame sender shift : Func} {m : Calls.State}
  {a : Spans} {j l : Schema.Span} {s t mid : Store} {obs : Machine.Obs} {w z : IOState obs}
  {xs ys : List Int} {fd : Int} {acc k u sent fuel : Nat}
  {b : Budget} {base : Meaning} {out : EchoBuffer.Result (IOState obs)}


variable {v : Full.Value}

structure Ends (s t : Store) (xs : List Int) (u acc : Nat) (stop : Bool) : Prop
    extends EchoWriteback.Slots t where
  array : t.locals[4]? = some (EchoParse.input xs)
  used : t.locals[5]? = some (number u .Usize)
  counter : t.locals[17]? = some (number acc .U64)
  stopped : t.locals[18]? = some (bit stop)
  before : ∀ i, i < 17 → i ≠ 4 → i ≠ 5 → t.locals[i]? = s.locals[i]?

theorem Framed.ended (h : Framed p frame m a s t w xs u k) (start : Start s fd xs u acc) :
    Ends s t xs u acc (decide (k = EchoBuffer.overflow)) := by
  have d := h.decision
  exact ⟨d.toChosen.toSlots,(d.keepOld 4 (by decide)).trans start.array,
    (d.keepOld 5 (by decide)).trans start.used,(d.keepOld 17 (by decide)).trans start.previous,
    d.stopped,fun i lt _ _ => d.keepOld i (by omega)⟩

theorem Framed.kept (h : Framed p frame m a s t w xs u k) (i : Nat) (lt : i < 17) :
    (EchoFrameCall.restored t v sent).locals[i]? = s.locals[i]? := by
  rw [EchoFrameCall.restored,EchoReceive.putOther (by omega : 27 ≠ i),
    EchoReceive.putOther (by omega : 26 ≠ i),EchoReceive.putOther (by omega : 26 ≠ i)]
  exact h.decision.keepOld i (by omega)

theorem Count.short (h : Count p sender m j l fd base b fuel w z t mid xs u k sent acc v)
    (framed : Framed p frame m a s t w xs u k) (short : sent < k) :
    Ends s mid xs u (acc+sent) true :=
  ⟨h.counted.toSlots,h.counted.array,h.counted.used,h.counted.total,
    by simpa only [decide_eq_true short] using h.counted.stopped,
    fun i lt _ _ => (h.counted.before i lt).trans (framed.kept i lt)⟩

structure Moved (p : Schema.Program) (shift : Func) (m : Calls.State)
    (mid next : Store) (z : IOState obs) (xs ys : List Int) (u k : Nat) : Prop where
  call : EchoWriteback.Moved p shift m.live m.input mid xs ys u k
  advance : EchoReceive.Trace p EchoWriteback.usedPath
    ⟨Machine.put m (EchoWriteback.finish mid ys),z.world,z.tape⟩ ⟨Machine.put m next,z.world,z.tape⟩

theorem Context.nextAt (ctx : Context p f frame sender shift m a j l)
    (start : Start s fd xs u acc) (framed : Framed p frame m a s t w xs u k)
    (count : Count p sender m j l fd base b fuel w z t mid xs u k k acc v)
    (run : EchoBuffer.Shift p m.input xs u k ys) :
    ∃ next, Moved p shift m mid next z xs ys u k ∧ Start next fd ys (u-k) (acc+k) ∧
      ∀ i, i < 17 → i ≠ 4 → i ≠ 5 → next.locals[i]? = s.locals[i]? := by
  obtain ⟨call,next,trace,done⟩ := EchoWriteback.advance ctx.caller ctx.write.access ctx.write.target
    count.entry count.counted start.ready run z.world z.tape
  have old := fun i lt ne₄ ne₅ => (done.before i lt ne₄ ne₅).trans (framed.kept i lt)
  exact ⟨next,⟨call,trace⟩,⟨done.toSlots,(old 0 (by decide) (by decide) (by decide)).trans start.socket,
    done.array,done.used,done.counter,done.running,call.ready,done.checked⟩,old⟩

#print axioms Count.short
#print axioms Context.nextAt
end Makoto.S1.HostLive.StaticFlow.Worker.Inner
