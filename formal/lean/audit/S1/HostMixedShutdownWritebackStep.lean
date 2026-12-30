import HostMixedShutdownWritebackAligned

/-! Transfer budget and control together for individual writeback
    instructions. The break arm drops the current loop sample. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open WorkerTurn (Mem Config)
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {g sender : Func} {worker b : Raw.Budget}
    {c d e : Config} {m u v : Mem} {a : Raw.Advice} {x : Nested.Stack}
open Raw.EchoBudget.Guards (Watch Bound Caller sampled)
open Raw (erase machine)
variable {view next first : Watch}
    {initial : Config} {before : Mem} {credit : Raw.EchoBudget.Tokens}
variable {code : Raw.Block} {i pc tick : Nat} {k : StmtKind} {sp : Span}
    {tail stack : Raw.Spine Raw.Window} {saved : EchoStart.Saved}

theorem Passage.chain (a : Passage p g b c m d u) (h : Passage p g b d u e v) :
    Passage p g b c m e v := by
  obtain ⟨x,first,ran⟩ := a
  obtain ⟨y,last,paid⟩ := h
  exact ⟨x+y,first.chain last,by omega⟩

theorem Credit.inTime (atOp : code[i]? = some ⟨k,pc,sp⟩)
    (paid : Credit p b (EchoStart.cursor saved tick (.block ⟨code,i⟩ :: tail)) view) :
    tick < b.steps := by
  obtain ⟨_,_,funded⟩ := paid
  simpa [EchoStart.cursor,spent,machine,Raw.advance,atOp] using Raw.EchoBudget.notSpent funded

theorem Credit.expense (paid : Credit p b c view)
    (room : spent machine b c = false) (ordinary : Raw.Full.place machine c.live.stack < 47)
    (ready : alignedService p g b c m = true)
    (hit : effectAt machine eng p g m c.live.stack = .ok ⟨u,a,none⟩)
    (go : (Raw.step machine p b a c).status = .running ∧
      (Raw.step machine p b a c).state = d)
    (seen : view.check p (erase machine c) m.calls.live.store a = some next) :
    Passage p g b c m d u ∧ Credit p b d next := by
  have shorter := Raw.decreases machine p b a c (by rw [go.1];rfl)
  rw [go.2] at shorter
  refine ⟨⟨1,?_,by omega⟩,paid.advance hit go.1 go.2 seen⟩
  constructor
  · intro fuel z s ran
    unfold alignedService at ready
    rw [Nat.add_comm,run]
    simp only [ready,room,Bool.not_false,Bool.and_self,guard,ite_true,Option.bind_eq_bind,
      pure,Option.bind_some,hit,go.1,go.2,ran]
  intro fuel turn
  rw [Nat.add_comm,find]
  have off : Raw.Full.place machine c.live.stack ≠ 47 := by omega
  have next : Raw.Full.place machine c.live.stack ≠ 52 := by omega
  have last : Raw.Full.place machine c.live.stack ≠ 53 := by omega
  simp only [room,Bool.not_false,guard,ite_true,Option.bind_eq_bind,pure,Option.bind_some]
  split
  · simp only [hit,go.1,go.2]
  simp only [hit,go.1,go.2]

theorem Credit.line (atOp : code[i]? = some ⟨k,pc,sp⟩) (before : pc < 47)
    (paid : Credit p b (EchoStart.cursor saved tick (.block ⟨code,i⟩ :: tail)) view)
    (ok : alignedService p g b (EchoStart.cursor saved tick (.block ⟨code,i⟩ :: tail)) m = true)
    (hit : Machine.perform p m k = .ok ⟨u,a,none⟩)
    (quiet : a.moreTasks = false)
    (go : let line := EchoStart.cursor saved (tick+1) (.block ⟨code,i+1⟩ :: tail)
      let out := Raw.act machine b line (Raw.plan p a ⟨k,pc,sp⟩)
      out.status = .running ∧ out.state = EchoStart.cursor saved (tick+1) stack)
    (checked : view.change 7 (Raw.plan p a ⟨k,pc,sp⟩) = next) :
    Passage p g b (EchoStart.cursor saved tick (.block ⟨code,i⟩ :: tail)) m
      (EchoStart.cursor saved (tick+1) stack) u ∧
    Credit p b (EchoStart.cursor saved (tick+1) stack) next := by
  have free := paid.inTime atOp
  refine paid.expense (a := a) ?_ ?_ ok ?_ ?_ ?_
  · simp [spent,machine,EchoStart.cursor,Raw.advance,atOp,free]
  · simp only [EchoStart.cursor,Raw.Full.place,machine,Raw.advance,atOp]
    exact before
  · simp only [EchoStart.cursor,effectAt,machine,Raw.advance,atOp,Option.map_some]
    exact hit
  · simp only [EchoStart.cursor,Raw.step,Raw.dispatch,machine,Raw.advance,atOp,
      Option.map_some,Raw.fetch,quiet,Bool.and_false,Bool.false_eq_true,ite_false,
      show ¬ tick+1 > b.steps by omega]
    exact go
  · simp only [EchoStart.cursor,erase,machine,Raw.eraseFrame,List.map_cons,Raw.eraseCont,
      Raw.EchoBudget.Guards.atPC atOp,Watch.check,quiet,Bool.and_false,Bool.false_eq_true,
      ite_false,checked,Option.pure_def]

theorem Credit.regular (atOp : code[i]? = some ⟨k,pc,sp⟩) (before : pc < 47)
    (paid : Credit p b (EchoStart.cursor saved tick (.block ⟨code,i⟩ :: tail)) view)
    (ok : alignedService p g b (EchoStart.cursor saved tick (.block ⟨code,i⟩ :: tail)) m = true)
    (hit : Machine.perform p m k = .ok {data := u})
    (go : Raw.plan p {} ⟨k,pc,sp⟩ = .next) :
    Passage p g b (EchoStart.cursor saved tick (.block ⟨code,i⟩ :: tail)) m
      (EchoStart.cursor saved (tick+1) (.block ⟨code,i+1⟩ :: tail)) u ∧
    Credit p b (EchoStart.cursor saved (tick+1) (.block ⟨code,i+1⟩ :: tail)) view := by
  refine paid.line atOp before ok hit rfl ?_ ?_
  · rw [go]; exact ⟨rfl,rfl⟩
  · rw [go]; rfl

#print axioms Passage.chain
#print axioms Credit.inTime
#print axioms Credit.expense
#print axioms Credit.line
#print axioms Credit.regular
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send
