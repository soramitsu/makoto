import HostTypedClockRead

/-! A sleeping singleton either continues immediately or is picked at
    its deadline. It does not consume a random draw. The scheduler's
    log keeps the delivered value, including repeated clock readings. -/
namespace Makoto.S1.Cooperative.Network.Typed.Clock
open Schema HostLive
open Raw.Full (number)
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {C : Type} {obs : Machine.Obs} {cur : Raw.Cursor C}
    {p : Schema.Program} {f : Func} {b : Raw.Budget}
    {m : Machine.Memory obs} {d : Machine.Change obs} {q : Raw.Config C}
    {r : Reading}

structure Meter where
  now : Nat := 0
  log : List (Nat × Reply Raw.Full.Value) := []

def Meter.advance (t : Meter) : Reading → Meter
  | .other => t
  | .steady z => ⟨max t.now z.toNat,(1,.data (number z .I64)) :: t.log⟩
  | .sleep rel d z =>
    ⟨max t.now (wakeAt t.now rel d),(1,.data (number z .I64)) :: t.log⟩

def Meter.pool (t : Meter) (seed : Seed) (ticks : Nat) : Pool Raw.Full.Value :=
  {seed,spent := ticks,now := t.now,log := t.log}

def single (seed : Seed) (t : Meter) (q : Raw.Config C) : System C Raw.Full.Value :=
  ⟨t.pool seed q.ticks,fun i => if i = 1 then some q else none⟩

def terminal (seed : Seed) (t : Meter) (value : Raw.Full.Value) (ticks : Nat) :
    System C Raw.Full.Value :=
  ⟨{t.pool seed ticks with stop := .returned value},fun _ => none⟩

variable {codes : Codes Raw.Full.Value} {t : Meter} {rel : Bool} {delay : Nat} {z : Int}

private theorem scheduled (seed : Seed) (ticks : Nat) (a : Answer Raw.Full.Value)
    (arg : a.arg = delay)
    (ok : (Reading.sleep rel delay z).accept codes t.now = true) :
    transit codes (t.pool seed ticks) a (.sleep rel) .switched .yield =
      (t.advance (.sleep rel delay z)).pool seed ticks := by
  have test : number z .I64 = codes.ok ∧
      (wakeAt t.now rel delay ≤ t.now ∨ wakeAt t.now rel delay ≠ never) := of_decide_eq_true ok
  let endTime := wakeAt t.now rel delay
  have act : sleep codes t.now a.arg rel ({id := 1} : Meta Raw.Full.Value) =
      if endTime ≤ t.now then (⟨1,.ready,none,false,false,false,none⟩,some codes.ok)
      else (⟨1,.sleep endTime,none,false,false,false,none⟩,none) := by
    rw [arg]
    rfl
  simp only [transit,effect,Meter.pool,act,Meter.advance,test.1]
  by_cases immediate : endTime ≤ t.now
  · rw [if_pos immediate,Nat.max_eq_left immediate]
    simp [block,record,answer,save]
    have same : max t.now t.now = t.now := Nat.max_self _
    change {t.pool seed ticks with now := max t.now t.now,log := (1,.data codes.ok) :: t.log} = _
    rw [same]
    rfl
  · have finite : endTime ≠ never := test.2.resolve_left immediate
    rw [if_neg immediate]
    let sleeper : Thread Unit Raw.Full.Value :=
      ⟨{id := 1,wait := .sleep endTime},()⟩
    have pickOne : pick seed [sleeper] = some ⟨sleeper,seed,some endTime⟩ := by
      have time : deadline sleeper = some endTime := by
        change (if endTime = never then none else some endTime) = _
        rw [if_neg finite]
      change (minimum (timed [sleeper])).map _ = _
      simp [timed,time,minimum]
    have one : (schedule codes
        {(t.pool seed ticks) with current := sleeper.status,rest := [sleeper]}) =
        (t.advance (.sleep rel delay z)).pool seed ticks := by
      simp only [schedule,Meter.pool,List.isEmpty_nil,Bool.not_true,Bool.false_eq_true,
        if_false,pickOne,Meter.advance,test.1]
      rfl
    simp [block,record,save]
    simpa only [Meter.pool,Meter.advance,test.1] using one

private theorem beginTick (seed : Seed) (idle : Raw.Full.Value)
    (fact : Valid cur p q m d r) (alone : d.advice.moreTasks = false) :
    let a := r.issue (encode idle d.advice)
    tick cur p b codes (single seed t q) a =
      commit cur p codes (single seed t q) a r.op
        (Raw.step cur p b {d.advice with switches := switches r.op} q) := by
  intro a
  have same : advise (single seed t q).pool a r.op =
      {d.advice with switches := switches r.op} := by
    have issued : a.localStep = d.advice := by cases r <;> rfl
    simp only [advise,issued]
    rw [alone]
    rfl
  change commit cur p codes (single seed t q) a (command cur p q)
    (Raw.step cur p b (advise (single seed t q).pool a (command cur p q)) q) = _
  rw [fact.cmd,same]

private theorem liveCommit {a : Answer Raw.Full.Value} {e : Raw.Event C}
    {op : Op} (seed : Seed) (u : Meter)
    (kind : op = .ordinary ∨ op = .steady ∨ ∃ rel, op = .sleep rel)
    (live : e.status ≠ .returned)
    (moved : transit codes (t.pool seed e.state.ticks) a op e.status e.mark =
      u.pool seed e.state.ticks) :
    commit cur p codes (single seed t q) a op e = single seed u e.state := by
  refine congr (congrArg System.mk moved) ?_
  funext i
  rcases kind with rfl|rfl|⟨rel,rfl⟩ <;>
    (by_cases h : i = 1) <;> simp [single,stacks,Meter.pool,live,h]

theorem running (seed : Seed) (idle : Raw.Full.Value)
    (fact : Valid cur p q m d r) (alone : d.advice.moreTasks = false)
    (quiet : d.advice.switches = false) (free : Raw.Full.spent cur b q = false)
    (accept : r.accept codes t.now = true)
    (status : (Raw.step cur p b d.advice q).status = .running) :
    tick cur p b codes (single seed t q) (r.issue (encode idle d.advice)) =
      single seed (t.advance r) (Raw.step cur p b d.advice q).state := by
  rw [beginTick seed idle fact alone]
  have same : {d.advice with switches := false} = d.advice := by rw [← quiet]
  cases r with
  | other =>
    simp only [Reading.op,switches,same]
    exact liveCommit seed _ (.inl rfl) (by simp [status]) (by rw [status]; rfl)
  | steady z =>
    simp only [Reading.op,switches,same]
    exact liveCommit seed _ (.inr (.inl rfl)) (by simp [status]) (by rw [status]; rfl)
  | sleep rel delay z =>
    simp only [Reading.op,switches,fact.switch (by simp) free]
    exact liveCommit (e := ⟨.yield,.switched,(Raw.step cur p b d.advice q).state⟩)
      seed _ (.inr (.inr ⟨rel,rfl⟩)) (by simp) (scheduled seed _ _ rfl accept)

theorem returned (seed : Seed) (v : Raw.Full.Value)
    (fact : Valid cur p q m d r) (alone : d.advice.moreTasks = false)
    (quiet : d.advice.switches = false) (val : d.result = some v)
    (status : (Raw.step cur p b d.advice q).status = .returned) :
    r = .other ∧ tick cur p b codes (single seed t q) (r.issue (encode v d.advice)) =
      terminal seed t v (Raw.step cur p b d.advice q).state.ticks := by
  have idle : r = .other := by
    by_cases is : r = .other
    · exact is
    have bad := (fact.inner is).1
    rw [val] at bad
    contradiction
  refine ⟨idle,?_⟩
  rw [beginTick seed v fact alone,idle]
  have same : {d.advice with switches := false} = d.advice := by rw [← quiet]
  simp only [Reading.op,switches,same,commit,status]
  refine congrArg (System.mk _) ?_
  funext i
  simp [single,stacks,Meter.pool,status]

#print axioms running
#print axioms returned
end Makoto.S1.Cooperative.Network.Typed.Clock
