import EchoWorkerRestore
import EchoFrameCallCode
import EchoWritebackCall

/-! Execute the windows around a frame test and the following sender
    invocation. Each callee certificate supplies its own return value. -/
namespace Makoto.S1.HostLive.StaticFlow.Worker.Inner
open Schema Raw Full Goal EchoFrameCall
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f frame sender shift : Func} {m : Calls.State}
  {a : Spans} {j l : Schema.Span} {s t mid : Store} {obs : Machine.Obs} {w z : IOState obs}
  {xs ys : List Int} {fd : Int} {acc k u sent fuel : Nat}
  {b : Budget} {base : Meaning} {out : EchoBuffer.Result (IOState obs)}

structure Context (p : Schema.Program) (f frame sender shift : Func) (m : Calls.State)
    (a : Spans) (j l : Schema.Span) : Prop where
  head : EchoFrameCall.Site p f frame sender a
  write : EchoWriteback.Site p f shift j l
  report : reportOK p sender = true
  active : m.live.fid = 7
  views : m.live.views = []
  room : 0 < m.room

theorem Context.caller (ctx : Context p f frame sender shift m a j l) : EchoReceive.Caller p f m :=
  ⟨ctx.head.worker,ctx.active,ctx.views,ctx.head.types⟩

structure Framed (p : Schema.Program) (frame : Func) (m : Calls.State) (a : Spans)
    (s t : Store) (w : IOState obs) (xs : List Int) (u k : Nat) : Prop where
  head : EchoReceive.Trace p [(23,.Let 19 headOp,({} : Advice))] ⟨Machine.put m s,w.world,w.tape⟩
    ⟨Machine.put m (headState s u),w.world,w.tape⟩
  test : readOperand (headState s u) (.Copy 19) = some (bit true,headState s u)
  lend : EchoReceive.Trace p [(24,checkOp,({} : Advice)),(25,frameOp,({} : Advice))]
    ⟨Machine.put m (headState s u),w.world,w.tape⟩ ⟨toFrame m (awaitFrame s u) frame xs u,w.world,w.tape⟩
  run : ∃ b fuel out,
    Calls.enter p 20 (EchoFrameInput.args (xs.take u) 4096) b fuel m.input = .success out ∧
    Calls.Ensures p 20 (EchoFrameInput.args (xs.take u) 4096) b fuel out m.input ∧
    out.value = number k .Usize ∧
    out.memory.live.store.locals[0]? = some (EchoParse.input (xs.take u)) ∧
    Calls.resume {m.live with store := awaitFrame s u} (some 22) [] out.value = some (returned s u k)
  branch : EchoReceive.Trace p (path a k) ⟨Machine.put m (returned s u k),w.world,w.tape⟩
    ⟨Machine.put m t,w.world,w.tape⟩
  decision : Decision s t xs u k

theorem Context.frameAt (ctx : Context p f frame sender shift m a j l)
    (start : Start s fd xs u acc) (positive : 0 < u) (w : IOState obs)
    (run : EchoBuffer.Frame p m.input xs u k) :
    ∃ t, Framed p frame m a s t w xs u k := by
  obtain ⟨head,test,lend⟩ := enter ctx.caller ctx.room ctx.head.access start positive w.world w.tape
  obtain ⟨b,n,out,t,ran,post,value,kept,resume,branch,decision⟩ :=
    EchoFrameCall.execute ctx.caller ctx.head.access start run a w.world w.tape
  exact ⟨t,head,test,lend,⟨b,n,out,ran,post,value,kept,resume⟩,branch,decision⟩

structure Count (p : Schema.Program) (sender : Func) (m : Calls.State) (j l : Schema.Span)
    (fd : Int) (base : Meaning) (b : Budget) (fuel : Nat) (w z : IOState obs)
    (t mid : Store) (xs : List Int) (u k sent acc : Nat) (v : Full.Value) : Prop where
  openSend : EchoReceive.Trace p [(35,sendOp,({} : Advice))] ⟨Machine.put m t,w.world,w.tape⟩
    ⟨toSend m t sender fd xs k,w.world,w.tape⟩
  returned : Progress p sender fd base obs m.input b fuel w xs k z sent v
  resume : Calls.resume {m.live with store := EchoReceive.put t 26 empty} (some 27) [(some ⟨26,[]⟩,v)]
    (number sent .Usize) = some (EchoFrameCall.restored t v sent)
  entry : EchoWriteback.Entry (EchoFrameCall.restored t v sent) xs u k sent acc
  update : EchoReceive.Trace p (EchoWriteback.countPath j l (decide (sent < k)))
    ⟨Machine.put m (EchoFrameCall.restored t v sent),z.world,z.tape⟩ ⟨Machine.put m mid,z.world,z.tape⟩
  counted : EchoWriteback.Counted (EchoFrameCall.restored t v sent) mid xs u k sent acc

theorem Context.countAt (ctx : Context p f frame sender shift m a j l)
    (start : Start s fd xs u acc) (framed : Framed p frame m a s t w xs u k)
    (pos : 0 < k) (inside : k ≤ u) (pending : sent ≤ k)
    (ran : Writes p sender fd base obs m.input b fuel w xs k z sent) :
    ∃ v mid, Count p sender m j l fd base b fuel w z t mid xs u k sent acc v := by
  obtain ⟨v,prog,resume,entry,_⟩ := Worker.restored ctx.head.access.sendFn ctx.report
    ctx.caller start framed.decision inside pending ran
  obtain ⟨mid,write,counted⟩ := EchoWriteback.count ctx.caller ctx.write.access entry j l z.world z.tape
  rcases route ctx.caller ctx.room ctx.head.access start framed.decision w.world w.tape with
    ⟨zero,_⟩|⟨full,_⟩|⟨_,_,_,call⟩
  · omega
  · have := start.ready.fits
    unfold EchoBuffer.overflow at full
    omega
  exact ⟨v,mid,call,prog,resume,entry,write,counted⟩

#print axioms Context.frameAt
#print axioms Context.countAt
end Makoto.S1.HostLive.StaticFlow.Worker.Inner
