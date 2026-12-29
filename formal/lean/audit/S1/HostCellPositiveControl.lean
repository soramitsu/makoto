import HostCellDecisionBound

/-! Recover the inner loop at the worker cursor after a positive
    receive. Run the real control machine up to the call to frame
    with the closure already occupying a saved stack entry. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Positive
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f frame sender : Func}
  {b : EchoStart.Body} {next : Span} {sp : EchoFrameCall.Spans}
  {inner : EchoHandoff.Inner} {code : Raw.Block} {saved : EchoStart.Saved}

def loopAt (c : WorkerTurn.Config) : Option StmtKind := do
  let .block win :: _ := c.live.stack | none
  let (stmt,_) ← Raw.machine.fetch win
  guard (c.live.fid == 7 && c.ticks == 22 && stmt.site == 22)
  return stmt.kind

def plan : List Raw.Advice := [{},{},{},{},{condition := true},{},{}]

def pending (b : EchoStart.Body) (inner : EchoHandoff.Inner) : Raw.Frame Raw.Window :=
  ⟨7,.block ⟨inner.body,2⟩ ::
    .loop ⟨22,[⟨.Let 19 EchoFrameCall.headOp,23,inner.head⟩],.Copy 19,inner.inv,inner.dec,inner.body⟩
      .body false :: b.inside 16,false,false⟩

def called (saved : EchoStart.Saved) (b : EchoStart.Body) (inner : EchoHandoff.Inner)
    (code : Raw.Block) : WorkerTurn.Config :=
  ⟨Raw.start Raw.machine 20 code,pending b inner :: saved,27⟩

theorem target (point : EchoHandoff.Bridge p f frame sender b next sp inner) :
    p.fns[20]? = some frame ∧ ∃ code, frame.body = some code := by
  have ok := point.call.access.frameInfo
  simp only [EchoFrameCall.frameOK,Calls.signature,Bool.and_eq_true,Option.isSome_iff_exists] at ok
  exact ⟨point.call.access.frameFn,ok.1.1.2.1⟩

theorem located (point : EchoHandoff.Bridge p f frame sender b next sp inner) :
    loopAt (EchoStart.cursor saved 22 (b.inside 15)) = some inner.kind := by
  obtain ⟨_,hit⟩ := point.loop
  simp [loopAt,EchoStart.cursor,EchoStart.Body.inside,EchoStart.Loop.body,
    Raw.machine,Raw.advance,hit,guard]

private theorem indexed {i j : Nat} {kind : StmtKind}
    (point : EchoHandoff.Bridge p f frame sender b next sp inner)
    (small : i < 9) (hit : (EchoFrameCall.sites sp)[i]? = some (j,kind)) :
    ∃ loc, inner.body[i]? = some ⟨kind,j,loc⟩ := by
  rw [← point.body,List.getElem?_map,List.getElem?_take_of_lt small] at hit
  obtain ⟨⟨op,site,loc⟩,whereAt,equal⟩ := Option.map_eq_some_iff.mp hit
  cases equal
  exact ⟨loc,whereAt⟩

theorem control (point : EchoHandoff.Bridge p f frame sender b next sp inner)
    (body : frame.body = some code) (one : saved.length = 1) :
    EchoStart.run p root.budget plan (EchoStart.cursor saved 22 (b.inside 15)) =
      some (called saved b inner code) := by
  obtain ⟨_,hit⟩ := point.loop
  obtain ⟨_,check⟩ := indexed (j := 24) (kind := EchoFrameCall.checkOp) point (by decide : 0 < 9) rfl
  obtain ⟨_,call⟩ := indexed (j := 25) (kind := EchoFrameCall.frameOp) point (by decide : 1 < 9) rfl
  simp only [EchoStart.run,plan,EchoStart.cursor,EchoStart.Body.inside,EchoStart.Loop.body,Raw.step,
    Raw.dispatch,Raw.phaseStep,Raw.machine,Raw.advance,List.cons_append,List.nil_append,
    List.getElem?_cons_zero,List.getElem?_cons_succ,List.getElem?_nil,Option.map_some,
    Option.map_none,Raw.Config.set,Nat.reduceAdd,Raw.fetch,Bool.and_false,ite_false,Bool.false_eq_true,
    hit,check,call,Raw.plan,Raw.atom,Raw.act,Raw.moving,EchoHandoff.Inner.kind,
    EchoFrameCall.frameOp,EchoFrameCall.checkOp,Raw.invoke,point.call.access.frameFn,body,one,
    root,ite_true,show ¬ 23 > 64 by decide,show ¬ 24 > 64 by decide,show ¬ 25 > 64 by decide,
    show ¬ 26 > 64 by decide,show ¬ 27 > 64 by decide,show ¬ 2 ≥ 3 by decide]
  rfl

#print axioms target
#print axioms located
#print axioms control
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Positive
