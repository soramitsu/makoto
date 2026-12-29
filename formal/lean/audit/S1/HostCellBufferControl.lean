import HostCellBufferDepth

/-! Replay the no-frame arm using the fetched statements and their actual
    effects. Test the root clock before each effect, including break. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Buffer
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open WorkerTurn (Config Mem)
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 8192

inductive Result where
  | cutoff (c : Config) (m : Mem)
  | done (c : Config) (m : Mem)

def run (p : Schema.Program) : Nat → Config → Mem → Option Result
  | 0,c,m => some (.done c m)
  | n+1,c,m => do
    if spent Raw.machine root.budget c then return .cutoff c m
    let .block win :: _ := c.live.stack | none
    let (stmt,_) ← Raw.machine.fetch win
    let .ok ⟨u,d,none⟩ := HostLive.Machine.perform p m stmt.kind | none
    let e := Raw.step Raw.machine p root.budget d c
    let .running := e.status | none
    run p n e.state u

variable {p : Schema.Program} {f frame sender : Func} {b : EchoStart.Body}
    {next : Span} {sp : EchoFrameCall.Spans} {inner : EchoHandoff.Inner}
    {m u : Mem} {n i : Nat} {k : StmtKind} {d : Raw.Advice} {loc : Span}
    {c t : Config} {w : Raw.Window} {tail : Raw.Spine Raw.Window}

private theorem advance (top : c.live.stack = .block w :: tail)
    (site : w.body[w.pc]? = some ⟨k,i,loc⟩)
    (ran : HostLive.Machine.perform p m k = .ok ⟨u,d,none⟩)
    (step : c.ticks < 64 → (Raw.step Raw.machine p root.budget d c).status = .running ∧
      (Raw.step Raw.machine p root.budget d c).state = t) :
    run p (n+1) c m =
      if c.ticks < 64 then run p n t u else some (.cutoff c m) := by
  have read : Raw.machine.fetch w = some (⟨k,i,loc⟩,{w with pc := w.pc + 1}) := by
    simp [Raw.machine,Raw.advance,site]
  rw [run]
  by_cases room : c.ticks < 64
  · obtain ⟨running,state⟩ := step room
    have free : spent Raw.machine root.budget c = false := by simp [spent,top,read,root,room]
    simp only [free,Bool.false_eq_true,if_false,top,read,ran,running,state,
      Option.bind_eq_bind,Option.bind_some,room,if_true]
    rfl
  · have full : spent Raw.machine root.budget c = true := by
      simp [spent,top,read,root,Nat.le_of_not_lt room]
    simp [full,room]

private theorem quiet (off : HostLive.Machine.marked p k = false)
    (ran : HostLive.Machine.perform p m k = .ok ⟨u,d,none⟩) :
    u.world = m.world ∧ u.tape = m.tape := by
  rw [HostLive.Machine.perform,if_neg (by simp [off])] at ran
  cases h : Calls.perform p m.calls k with
  | error => rw [h] at ran; contradiction
  | ok a => rw [h,HostLive.Machine.ordinary] at ran
            have eq := congrArg (fun r : HostLive.Machine.Change emptyObs => r.data) (Except.ok.inj ran)
            dsimp only at eq
            rw [← eq]; exact ⟨rfl,rfl⟩

private theorem indexed {j : Nat}
    (point : EchoHandoff.Bridge p f frame sender b next sp inner)
    (small : i < 9) (hit : (EchoFrameCall.sites sp)[i]? = some (j,k)) :
    ∃ loc, inner.body[i]? = some ⟨k,j,loc⟩ := by
  rw [← point.body,List.getElem?_map,List.getElem?_take_of_lt small] at hit
  obtain ⟨⟨op,site,loc⟩,whereAt,equal⟩ := Option.map_eq_some_iff.mp hit
  cases equal
  exact ⟨loc,whereAt⟩

def Limit (c : Config) (m : Mem) (a : Config) (u : Mem) : Prop :=
  c.ticks + 4 > 64 ∧ a.ticks = 64 ∧ spent Raw.machine root.budget a = true ∧
    place Raw.machine a.live.stack = 26 + (64 - c.ticks) ∧ a.saved = c.saved ∧
    u.world = m.world ∧ u.tape = m.tape

def cursor (c : Config) (b : EchoStart.Body) :=
  EchoStart.cursor c.saved (c.ticks+4) (b.inside 16)

theorem branch (point : EchoHandoff.Bridge p f frame sender b next sp inner)
    (start : c.live = Positive.pending b inner) (ticks : c.ticks ≤ 64)
    (ops : EchoReceive.Trace p (EchoFrameCall.path sp 0) m u) :
    (∃ a x, run p 4 c m = some (.cutoff a x) ∧ Limit c m a x) ∨
    (c.ticks+4 ≤ 64 ∧ run p 4 c m = some (.done (cursor c b) u)) := by
  obtain ⟨l0,q0⟩ := indexed (k := .Let 23 (.Use (.Copy 22))) (j := 26) point (by decide : 2 < 9) rfl
  obtain ⟨l1,q1⟩ := indexed (k := .Let 24 EchoFrameCall.small) (j := 27) point (by decide : 3 < 9) rfl
  obtain ⟨l2,q2⟩ := indexed (k := .If (.Copy 24) (EchoFrameCall.shortArm sp) []) (j := 28)
    point (by decide : 4 < 9) rfl
  let rest : Raw.Spine Raw.Window := .loop
    ⟨22,[⟨.Let 19 EchoFrameCall.headOp,23,inner.head⟩],.Copy 19,inner.inv,inner.dec,inner.body⟩
      .body false :: b.inside 16
  let atPc (i : Nat) := EchoStart.cursor c.saved (c.ticks+i) (.block ⟨inner.body,2+i⟩ :: rest)
  let breaking := EchoStart.cursor c.saved (c.ticks+3)
    (.block ⟨EchoFrameCall.shortArm sp,0⟩ :: .block ⟨inner.body,5⟩ :: rest)
  have atStart : c = atPc 0 := by
    show c = ⟨Positive.pending b inner,c.saved,c.ticks⟩
    rw [← start]
  change EchoReceive.Trace p [(26,.Let 23 (.Use (.Copy 22)),{}),
    (27,.Let 24 EchoFrameCall.small,{}),
    (28,.If (.Copy 24) (EchoFrameCall.shortArm sp) [],{condition := true}),
    (29,.Break 0,{})] m u at ops
  cases ops with | @step _ _ _ _ _ u1 _ first one =>
  cases one with | @step _ _ _ _ _ u2 _ second two =>
  cases two with | @step _ _ _ _ _ u3 _ third three =>
  cases three with | @step _ _ _ _ _ _ _ fourth endAt =>
  cases endAt
  have top (i : Nat) : (atPc i).live.stack = .block ⟨inner.body,2+i⟩ :: rest := rfl
  have one := advance (n := 3) (t := atPc 1) (top 0) q0 first (by
    intro enough
    have room : ¬ c.ticks + 1 > 64 := by exact Nat.not_lt_of_ge enough
    simp only [atPc,EchoStart.cursor,Raw.step,Raw.dispatch,Raw.machine,Raw.advance,q0,Raw.fetch,
      root,Nat.reduceAdd,Option.map_some,Bool.and_false,Bool.false_eq_true,if_false,room]
    exact ⟨rfl,rfl⟩)
  have two := advance (n := 2) (t := atPc 2) (top 1) q1 second (by
    intro enough
    have room : ¬ c.ticks + 1 + 1 > 64 := by exact Nat.not_lt_of_ge enough
    simp only [atPc,EchoStart.cursor,Raw.step,Raw.dispatch,Raw.machine,Raw.advance,q1,Raw.fetch,
      root,Nat.reduceAdd,Option.map_some,Bool.and_false,Bool.false_eq_true,if_false,room]
    exact ⟨rfl,rfl⟩)
  have three := advance (n := 1) (t := breaking) (top 2) q2 third (by
    intro enough
    have room : ¬ c.ticks + 2 + 1 > 64 := by exact Nat.not_lt_of_ge enough
    simp only [atPc,EchoStart.cursor,Raw.step,Raw.dispatch,Raw.machine,Raw.advance,q2,Raw.fetch,
      root,Nat.reduceAdd,Option.map_some,Bool.and_false,Bool.false_eq_true,if_false,room]
    exact ⟨rfl,rfl⟩)
  have four := advance (n := 0) (c := breaking) (w := ⟨EchoFrameCall.shortArm sp,0⟩)
    (tail := .block ⟨inner.body,5⟩ :: rest) (t := cursor c b) rfl
    (by exact (rfl : (EchoFrameCall.shortArm sp)[0]? = some ⟨.Break 0,29,sp.short⟩)) fourth (by
      intro enough
      have room : ¬ c.ticks + 3 + 1 > 64 := by exact Nat.not_lt_of_ge enough
      simp only [breaking,EchoStart.cursor,Raw.step,Raw.dispatch,Raw.machine,Raw.advance,
        EchoFrameCall.shortArm,List.getElem?_cons_zero,Raw.fetch,root,Option.map_some,
        Bool.and_false,Bool.false_eq_true,if_false,room]
      exact ⟨rfl,rfl⟩)
  obtain ⟨w1,t1⟩ := quiet rfl first
  obtain ⟨w2,t2⟩ := quiet rfl second
  obtain ⟨w3,t3⟩ := quiet rfl third
  rw [← atStart] at one
  simp only [show (atPc 1).ticks = c.ticks+1 from rfl,show (atPc 2).ticks = c.ticks+2 from rfl,
    show breaking.ticks = c.ticks+3 from rfl] at two three four
  rw [one]
  split
  · rw [two]
    split
    · rw [three]
      split
      · rw [four]
        split
        · exact .inr ⟨by omega,rfl⟩
        · refine .inl ⟨_,_,rfl,by omega,?_,?_,?_,rfl,w3.trans (w2.trans w1),t3.trans (t2.trans t1)⟩
          all_goals simp [breaking,EchoStart.cursor,spent,Raw.Full.place,Raw.machine,Raw.advance,root,
            EchoFrameCall.shortArm] <;> omega
      · refine .inl ⟨_,_,rfl,by omega,?_,?_,?_,rfl,w2.trans w1,t2.trans t1⟩
        all_goals simp [atPc,EchoStart.cursor,spent,Raw.Full.place,Raw.machine,Raw.advance,root,q2] <;> omega
    · refine .inl ⟨_,_,rfl,by omega,?_,?_,?_,rfl,w1,t1⟩
      all_goals simp [atPc,EchoStart.cursor,spent,Raw.Full.place,Raw.machine,Raw.advance,root,q1] <;> omega
  · refine .inl ⟨_,_,rfl,by omega,by omega,?_,?_,rfl,rfl,rfl⟩
    all_goals simp [start,Positive.pending,spent,Raw.Full.place,Raw.machine,Raw.advance,root,q0] <;> omega

#print axioms branch
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Buffer
