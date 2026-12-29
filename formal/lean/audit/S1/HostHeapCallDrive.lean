import HostHeapCallControl

namespace Makoto.S1.HostReserve.StaticBox
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 5000000

variable {obs : Obs} {p : Schema.Program} {f : Func} {s : Memory obs}
  {b : Raw.Budget} {c : Config Window} {x next : Window} {k : Spine Window}
  {op : StmtKind} {site : Nat} {loc : Span} {st u : Static.St}

theorem nextOp {l i : Nat} {o : Schema.Operand}
    (alloc : BoxOracle.check p f st l i o = some u) (site : Nat) (loc : Span) :
    Raw.plan p {} ⟨call l i o,site,loc⟩ = .next := by
  simp only [BoxOracle.check,Option.bind_eq_bind,Option.bind_eq_some_iff] at alloc
  obtain ⟨ty,decl,_⟩ := alloc
  obtain ⟨g,fn,no⟩ := BoxOracle.bodyless decl
  simp [call,Raw.plan,Raw.invoke,fn,no]

/-- A checked edge inside any stack consumes one oracle answer and
    three steps. It returns to the original post-call continuation. -/
theorem driveCall
    (live : StaticSite.Frame p f (Calls.viewsOf f) st s.host.calls)
    (closed : Static.Closed p f) (standing : Calls.Stands p f s.host.calls.live)
    (synced : Calls.Synced b c s.host.calls) (stock : 0 < s.stock.length)
    (top : c.live.stack = .block x :: k)
    (found : machine.fetch x = some (⟨op,site,loc⟩,next))
    (ok : check p f st op = some u)
    (time : c.ticks+3 ≤ b.steps) (depth : c.saved.length+1 < b.depth)
    (oracle : Oracle) (root : Func) (n : Nat) :
    ∃ child up t out l o,
      drive machine (HostReserve.engine obs oracle) p root b (n+3) c s =
        (((drive machine (HostReserve.engine obs oracle) p root b n
          (Stack.resume c next k 3) (returned s t out)).before {data := returned s t out}).before
          {data := commit (entered s child up) t}).before {data := entered s child up} ∧
      BoxOracle.Response oracle (box (entered s child up)) l o t ∧
      Calls.Fixed p f s.host.calls.live.store out ∧
      StaticSite.Frame p f (Calls.viewsOf f) u (returned s t out).host.calls := by
  obtain ⟨dst,j,args,ghosts,g,l,i,o,first,sp,arg,last,ep,z,done,rfl,fn,body,plain,
    decl,quiet,callee,ready,alloc,exitQuiet,leave⟩ := checked ok
  cases names : s.stock with
  | nil => simp [names] at stock
  | cons a ids =>
    rcases roundTrip fn body plain decl live closed standing quiet callee names ready alloc exitQuiet
        leave oracle with ⟨_,limit⟩ | complete
    · obtain ⟨height,room,_⟩ := synced
      simp only [Calls.State.depth] at room
      omega
    obtain ⟨child,up,t,out,_,_,enter,place,endStep,one,two,answer,fixed,frame⟩ := complete
    exact ⟨child,up,t,out,l,o,Stack.nested top found fn body (nextOp alloc first sp)
      time depth enter place endStep one two frame.shape root n,answer,fixed,frame⟩

end Makoto.S1.HostReserve.StaticBox
