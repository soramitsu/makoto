import EchoInnerResult

/-! Lift the buffer recursion into traces on worker stores. Every complete
    send visits the guard again on the returned array. Only the sender
    changes the host state. Child runs use separate call budgets. -/
namespace Makoto.S1.HostLive.StaticFlow.Worker.Inner
open Schema Raw Full Goal EchoFrameCall
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f frame sender shift : Func} {m : Calls.State}
  {a : Spans} {j l : Schema.Span} {s t mid : Store} {obs : Machine.Obs} {w z : IOState obs}
  {xs ys : List Int} {fd : Int} {acc k u sent fuel : Nat}
  {b : Budget} {base : Meaning} {out : EchoBuffer.Result (IOState obs)}


inductive Steps (p : Schema.Program) (frame sender shift : Func) (m : Calls.State)
    (a : Spans) (j l : Schema.Span) (fd : Int) (base : Meaning) (b : Budget) (fuel : Nat)
    {obs : Machine.Obs} :
    Store → IOState obs → List Int → Nat → Nat → Store → EchoBuffer.Result (IOState obs) → Prop where
  | empty {s : _} {w : IOState obs} {acc xs : _} :
      EchoReceive.Trace p [(23,.Let 19 headOp,({} : Advice))] ⟨Machine.put m s,w.world,w.tape⟩
        ⟨Machine.put m (headState s 0),w.world,w.tape⟩ →
      readOperand (headState s 0) (.Copy 19) = some (bit false,headState s 0) →
      Steps p frame sender shift m a j l fd base b fuel s w xs 0 acc (headState s 0) ⟨w,xs,0,[],false,0⟩
  | wait {s w xs u acc t : _} : Framed p frame m a s t w xs u 0 →
      Steps p frame sender shift m a j l fd base b fuel s w xs u acc t ⟨w,xs,u,[],false,1⟩
  | full {s w xs u acc t : _} : Framed p frame m a s t w xs u EchoBuffer.overflow →
      Steps p frame sender shift m a j l fd base b fuel s w xs u acc t ⟨w,xs,u,[],true,1⟩
  | short {s w xs u acc t mid k z sent v : _} :
      Framed p frame m a s t w xs u k →
      Count p sender m j l fd base b fuel w z t mid xs u k sent acc v → sent < k →
      Steps p frame sender shift m a j l fd base b fuel s w xs u acc mid
        ⟨z,xs,u,(EchoBuffer.view xs u).take sent,true,1⟩
  | next {s w xs u acc t mid k z v ys next finalStore out : _} :
      Framed p frame m a s t w xs u k →
      Count p sender m j l fd base b fuel w z t mid xs u k k acc v →
      Moved p shift m mid next z xs ys u k →
      Steps p frame sender shift m a j l fd base b fuel next z ys (u-k) (acc+k) finalStore out →
      Steps p frame sender shift m a j l fd base b fuel s w xs u acc finalStore
        {out with sent := (EchoBuffer.view xs u).take k ++ out.sent, attempts := out.attempts + 1}

theorem follow (ctx : Context p f frame sender shift m a j l)
    (drain : EchoBuffer.Drain p m.input (Writes p sender fd base obs m.input b fuel) w xs u out)
    (start : Start s fd xs u acc) :
    ∃ finalStore, Steps p frame sender shift m a j l fd base b fuel s w xs u acc finalStore out ∧
      Ends s finalStore out.buffer out.used (acc+out.sent.length) out.stop := by
  induction drain generalizing s acc with
  | @empty w xs =>
    obtain ⟨step,test⟩ := beginHead (w := w.world) (rs := w.tape) ctx.caller start.toSlots start.used
    have old : ∀ i, i < 19 → (headState s 0).locals[i]? = s.locals[i]? :=
      fun _ _ => EchoReceive.putOther (by omega)
    exact ⟨_,.empty (.step step (.done _)) test,start.toSlots.put 19 (EchoReceive.bitFree ..),
      (old 4 (by decide)).trans start.array,(old 5 (by decide)).trans start.used,
      (old 17 (by decide)).trans start.previous,(old 18 (by decide)).trans start.running,
      fun i lt _ _ => old i (by omega)⟩
  | @wait w xs u pos run =>
    obtain ⟨t,framed⟩ := ctx.frameAt start pos w run
    exact ⟨_,.wait framed,framed.ended start⟩
  | @full w xs u pos run =>
    obtain ⟨t,framed⟩ := ctx.frameAt start pos w run
    exact ⟨_,.full framed,framed.ended start⟩
  | @short w xs u k z sent pos le run write lt =>
    obtain ⟨t,framed⟩ := ctx.frameAt start (by omega) w run
    obtain ⟨v,mid,count⟩ := ctx.countAt start framed pos le (Nat.le_of_lt lt) write
    refine ⟨_,.short framed count lt,?_⟩
    simpa only [List.length_take,start.ready.length,Nat.min_eq_left (show sent ≤ u by omega)]
      using count.short framed lt
  | @next w xs u k z ys out pos le run write shiftRun rest ih =>
    obtain ⟨t,framed⟩ := ctx.frameAt start (by omega) w run
    obtain ⟨v,mid,count⟩ := ctx.countAt start framed pos le (Nat.le_refl k) write
    obtain ⟨next,move,head,old⟩ := ctx.nextAt start framed count shiftRun
    obtain ⟨finalStore,trace,done⟩ := ih head
    refine ⟨_,.next framed count move trace,done.toSlots,done.array,done.used,?_,done.stopped,
      fun i lt x y => (done.before i lt x y).trans (old i lt x y)⟩
    simpa only [List.length_append,List.length_take,start.ready.length,Nat.min_eq_left le,Nat.add_assoc]
      using done.counter

#print axioms follow
end Makoto.S1.HostLive.StaticFlow.Worker.Inner
