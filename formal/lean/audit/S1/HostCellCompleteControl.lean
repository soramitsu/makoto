import HostCellParserProgram

/-! From worker PC 2 through the sender call. The two empty else
    blocks pop without spending ticks. The other seven transitions
    execute fetched effects with the original budget. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Complete
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open WorkerTurn (Config Mem)
open Positive (used prefixBytes)
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

inductive Result where
  | cutoff (c : Config) (m : Mem)
  | done (c : Config) (m : Mem)

def run (p : Schema.Program) (f : Func) : Nat → Config → Mem → Option Result
  | 0,c,m => some (.done c m)
  | n+1,c,m => do
    if spent Raw.machine root.budget c then return .cutoff c m
    let .ok ⟨u,d,none⟩ := effectAt Raw.machine (HostLive.Machine.engine emptyObs) p f m c.live.stack
      | none
    let e := Raw.step Raw.machine p root.budget d c
    let .running := e.status | none
    run p f n e.state u

def Limit (base : Config) (input : Mem) (c : Config) (m : Mem) : Prop :=
  base.ticks + 7 > 64 ∧ c.ticks = 64 ∧ spent Raw.machine root.budget c = true ∧
    place Raw.machine c.live.stack ∈ [26,27,28,30,31,34,35] ∧
    c.live.fid = 7 ∧ c.saved = base.saved ∧ m.world = input.world ∧ m.tape = input.tape

def Arrives (p : Schema.Program) (f : Func) (base : Config) (input : Mem)
    (finish : Config) (out : Mem) (n : Nat) (c : Config) (m : Mem) : Prop :=
  (∃ t u, run p f n c m = some (.cutoff t u) ∧ Limit base input t u) ∨
  (base.ticks + 7 ≤ 64 ∧ run p f n c m = some (.done finish out))

def pending (b : EchoStart.Body) (inner : EchoHandoff.Inner) (i : Nat) : Raw.Frame Raw.Window :=
  ⟨7,.block ⟨inner.body,i⟩ ::
    .loop ⟨22,[⟨.Let 19 EchoFrameCall.headOp,23,inner.head⟩],.Copy 19,inner.inv,inner.dec,inner.body⟩
      .body false :: b.inside 16,false,false⟩

def atPc (base : Config) (b : EchoStart.Body) (inner : EchoHandoff.Inner) (i : Nat) : Config :=
  ⟨pending b inner (2+i),base.saved,base.ticks+i⟩

def entered (base : Config) (b : EchoStart.Body) (inner : EchoHandoff.Inner) (code : Raw.Block) : Config :=
  ⟨Raw.start Raw.machine 5 code,pending b inner 9 :: base.saved,base.ticks+7⟩

def arm (c : Config) := c.set (.block ⟨[],0⟩ :: c.live.stack)

variable {p : Schema.Program} {f frame sender : Func} {b : EchoStart.Body}
    {next : Span} {sp : EchoFrameCall.Spans} {inner : EchoHandoff.Inner}
    {input m u out : Mem} {n i j : Nat} {k : StmtKind} {d : Raw.Advice} {loc : Span}
    {base finish c t : Config} {code : Raw.Block}

private theorem pop (later : Arrives p f base input finish out n c m) :
    Arrives p f base input finish out (n+1) (arm c) m := by
  have same : run p f (n+1) (arm c) m = run p f n c m := by rw [run]; rfl
  unfold Arrives
  rw [same]
  exact later

private theorem quiet (off : HostLive.Machine.marked p k = false)
    (ran : HostLive.Machine.perform p m k = .ok ⟨u,d,none⟩)
    (same : m.world = input.world ∧ m.tape = input.tape) :
    u.world = input.world ∧ u.tape = input.tape := by
  rw [HostLive.Machine.perform,if_neg (by simp [off])] at ran
  cases h : Calls.perform p m.calls k with
  | error => rw [h] at ran; contradiction
  | ok a =>
    rw [h,HostLive.Machine.ordinary] at ran
    have eq := congrArg (fun r : HostLive.Machine.Change emptyObs => r.data) (Except.ok.inj ran)
    dsimp only at eq
    rw [← eq]; exact same

private theorem advance
    (site : inner.body[2+i]? = some ⟨k,j,loc⟩)
    (allowed : j ∈ [26,27,28,30,31,34,35]) (few : i < 7) (now : base.ticks + i ≤ 64)
    (same : m.world = input.world ∧ m.tape = input.tape)
    (ran : HostLive.Machine.perform p m k = .ok ⟨u,{},none⟩)
    (step :
      let e := Raw.act Raw.machine root.budget (atPc base b inner (i+1)) (Raw.plan p {} ⟨k,j,loc⟩)
      e.status = .running ∧ e.state = t)
    (later : base.ticks + (i+1) ≤ 64 → Arrives p f base input finish out n t u) :
    Arrives p f base input finish out (n+1) (atPc base b inner i) m := by
  let a := atPc base b inner i
  have read : Raw.machine.fetch ⟨inner.body,2+i⟩ = some (⟨k,j,loc⟩,⟨inner.body,2+i+1⟩) := by
    simp [Raw.machine,Raw.advance,site]
  by_cases room : base.ticks + (i+1) ≤ 64
  · have act : let e := Raw.step Raw.machine p root.budget {} a
               e.status = .running ∧ e.state = t := by
      have enough : ¬ base.ticks + i + 1 > 64 := by omega
      simp only [a,atPc,pending,Raw.step,Raw.dispatch,read,Raw.fetch,Bool.and_false,
        Bool.false_eq_true,if_false,root,enough]
      exact step
    obtain ⟨running,state⟩ := act
    have free : spent Raw.machine root.budget a = false := by
      simp [spent,a,atPc,pending,read,root]; omega
    have data : effectAt Raw.machine (HostLive.Machine.engine emptyObs) p f m a.live.stack =
        .ok ⟨u,{},none⟩ := by
      simp only [a,atPc,pending,effectAt,read]
      exact ran
    have move : run p f (n+1) a m = run p f n t u := by
      rw [run]
      simp only [free,Bool.false_eq_true,if_false,data,running,state]
      rfl
    change Arrives _ _ _ _ _ _ _ a _
    unfold Arrives
    rw [move]
    exact later room
  · have full : spent Raw.machine root.budget a = true := by
      simp [spent,a,atPc,pending,read,root]; omega
    change Arrives _ _ _ _ _ _ _ a _
    refine .inl ⟨a,m,by rw [run]; simp [full],by omega,by change base.ticks+i = 64; omega,
      full,?_,rfl,rfl,same⟩
    simpa only [a,atPc,pending,Raw.Full.place,read,Option.map_some,Option.getD_some] using allowed

private theorem indexed
    (point : EchoHandoff.Bridge p f frame sender b next sp inner)
    (small : 2+i < 9) (hit : (EchoFrameCall.sites sp)[2+i]? = some (j,k)) :
    ∃ loc, inner.body[2+i]? = some ⟨k,j,loc⟩ := by
  rw [← point.body,List.getElem?_map,List.getElem?_take_of_lt small] at hit
  obtain ⟨⟨op,site,loc⟩,whereAt,equal⟩ := Option.map_eq_some_iff.mp hit
  cases equal
  exact ⟨loc,whereAt⟩

theorem control {len : Nat}
    (point : EchoHandoff.Bridge p f frame sender b next sp inner)
    (body : sender.body = some code)
    (start : base.live = Positive.pending b inner) (ticks : base.ticks ≤ 64)
    (below : base.saved.length = 1) (nonzero : len ≠ 0) (finite : len ≠ EchoBuffer.overflow)
    (ops : EchoReceive.Trace p (EchoFrameCall.path sp len) input m)
    (call : HostLive.Machine.perform p m EchoFrameCall.sendOp = .ok ⟨out,{},none⟩) :
    Arrives p f base input (entered base b inner code) out 9 base input := by
  obtain ⟨_,q0⟩ := indexed (i := 0) (k := .Let 23 (.Use (.Copy 22))) (j := 26) point (by decide) rfl
  obtain ⟨_,q1⟩ := indexed (i := 1) (k := .Let 24 EchoFrameCall.small) (j := 27) point (by decide) rfl
  obtain ⟨_,q2⟩ := indexed (i := 2) (k := .If (.Copy 24) (EchoFrameCall.shortArm sp) []) (j := 28)
    point (by decide) rfl
  obtain ⟨_,q3⟩ := indexed (i := 3) (k := .Let 25 EchoFrameCall.long) (j := 30) point (by decide) rfl
  obtain ⟨_,q4⟩ := indexed (i := 4) (k := .If (.Copy 25) (EchoFrameCall.longArm sp) []) (j := 31)
    point (by decide) rfl
  obtain ⟨_,q5⟩ := indexed (i := 5) (k := .Let 26 EchoFrameCall.record) (j := 34) point (by decide) rfl
  obtain ⟨_,q6⟩ := indexed (i := 6) (k := EchoFrameCall.sendOp) (j := 35) point (by decide) rfl
  simp only [EchoFrameCall.path,if_neg nonzero,if_neg finite,decide_eq_false nonzero,
    decide_eq_false finite,List.cons_append,List.nil_append] at ops
  cases ops with | @step _ _ _ _ _ u1 _ first one =>
  cases one with | @step _ _ _ _ _ u2 _ second two =>
  cases two with | @step _ _ _ _ _ u3 _ third three =>
  cases three with | @step _ _ _ _ _ u4 _ fourth four =>
  cases four with | @step _ _ _ _ _ u5 _ fifth five =>
  cases five with | @step _ _ _ _ _ _ _ sixth endAt =>
  cases endAt
  have before : input.world = input.world ∧ input.tape = input.tape := ⟨rfl,rfl⟩
  have same1 := quiet rfl first before
  have same2 := quiet rfl second same1
  have same3 := quiet rfl third same2
  have same4 := quiet rfl fourth same3
  have same5 := quiet rfl fifth same4
  have same6 := quiet rfl sixth same5
  have atStart : base = atPc base b inner 0 := by
    show base = ⟨Positive.pending b inner,base.saved,base.ticks⟩
    rw [← start]
  conv => arg 8; rw [atStart]
  refine advance (t := atPc base b inner 1) q0 (by decide) (by decide) ticks before first ⟨rfl,rfl⟩ ?_
  intro t1
  refine advance (t := atPc base b inner 2) q1 (by decide) (by decide) t1 same1 second ⟨rfl,rfl⟩ ?_
  intro t2
  refine advance (t := arm (atPc base b inner 3)) q2 (by decide) (by decide) t2 same2 third ⟨rfl,rfl⟩ ?_
  intro t3
  apply pop
  refine advance (t := atPc base b inner 4) q3 (by decide) (by decide) t3 same3 fourth ⟨rfl,rfl⟩ ?_
  intro t4
  refine advance (t := arm (atPc base b inner 5)) q4 (by decide) (by decide) t4 same4 fifth ⟨rfl,rfl⟩ ?_
  intro t5
  apply pop
  refine advance (t := atPc base b inner 6) q5 (by decide) (by decide) t5 same5 sixth ⟨rfl,rfl⟩ ?_
  intro t6
  refine advance (t := entered base b inner code) q6 (by decide) (by decide) t6 same6 call ?_ ?_
  · simp only [EchoFrameCall.sendOp,Raw.plan,Raw.invoke,Bool.false_eq_true,if_false,
      point.call.access.sendFn,body,Raw.act,atPc,below,root,show ¬ 1 + 1 ≥ 3 by decide]
    exact ⟨trivial,rfl⟩
  · exact fun t7 => .inr ⟨t7,rfl⟩

#print axioms control

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Complete
