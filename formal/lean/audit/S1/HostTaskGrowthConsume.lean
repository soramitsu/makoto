import HostTaskGrowthRoster

/-! Inspect the slot 35 answer before the clock check. Only the
    earlier first grant leaves four ticks on the second reply. At
    the new deadline a grant has detached its task and a refusal
    has reached the close call without charging the counter. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Growth
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {bs : List UInt8} {p : Schema.Program} {yes allow : Bool}
    {q v u w : Mutex.Start} {r t last : Mutex.Table} {i : Nat} {x : Int}

def stage (v : Mutex.Start) (yes allow : Bool) : Bool :=
  v.ctrl.ticks == endAt yes && spent Raw.machine allowance v.ctrl == !yes &&
    (v.aux 1).isNone && spent Raw.machine root.budget v.ctrl &&
    !Mutex.Accept.sharedCopy v && Again.atPC v == 55 &&
    Cycle.reply (secondStamp yes) v == some allow

def cleared (u : Mutex.Start) (allow : Bool) : Bool :=
  [35,36,37,39].all (fun i => (u.aux i).isNone) &&
    Again.atPC u == (if allow then 32 else 61) &&
    match u.aux 38 with
    | none => allow
    | some (.record 3 []) => !allow
    | _ => false

def ended (p : Schema.Program) (u : Mutex.Start) : Bool :=
  u.ctrl.ticks == 88 && spent Raw.machine allowance u.ctrl &&
    match (fresh p).dispatch u with
    | .fault .limit => true
    | _ => false

def exactTurn (p : Schema.Program) (v : Mutex.Start) (yes allow : Bool) :
    Option Mutex.Start := do
  guard (stage v yes allow)
  let .fault .limit := (current p).dispatch v | none
  if yes then
    let (s,reply,u) ← Cycle.consume p allowance v
    guard (decide (s = secondStamp true) && reply == allow && cleared u allow && ended p u)
    return u
  else
    guard (ended p v)
    return v

theorem override (old : (current p).dispatch v = .fault .limit)
    (time : spent Raw.machine allowance v.ctrl = false)
    (action : Cycle.extra p allowance v = some (.next u)) : (fresh p).dispatch v = .next u := by
  simp only [fresh,current,machine,driver,fallback] at old ⊢
  cases built : make p allowance v with
  | some => simp [built] at old
  | none =>
    cases wrap : wrapper p allowance v with
    | some => simp [built,wrap] at old
    | none =>
      simp only [built,wrap] at old ⊢
      simp [recovered,fill,retry,old,time,action]

theorem opening (ok : stage v yes allow = true) :
    v.ctrl.ticks = endAt yes ∧ spent Raw.machine allowance v.ctrl = !yes ∧
    Again.atPC v = 55 ∧
    v.aux 35 = some (HostSpawn.answer (if allow then some (firstFree yes) else none)) := by
  simp only [stage,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨tick,time⟩,_⟩,_⟩,_⟩,site⟩,read⟩ := ok
  refine ⟨tick,time,site,?_⟩
  have eq := congrArg (fun x : Mutex.Start => x.aux 35) (Cycle.rebound read)
  cases yes <;> cases allow <;> exact eq.symm

theorem finished (ok : ended p u = true) :
    u.ctrl.ticks = 88 ∧ spent Raw.machine allowance u.ctrl = true ∧
    (fresh p).dispatch u = .fault .limit := by
  simp only [ended,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨tick,stop⟩,ok⟩ := ok
  split at ok <;> try contradiction
  exact ⟨tick,stop,by assumption⟩

theorem advanced (start : stage v true allow = true)
    (old : (current p).dispatch v = .fault .limit)
    (use : Cycle.consume p allowance v = some (secondStamp true,allow,u)) :
    (fresh p).dispatch v = .next u := by
  apply override old (opening start).2.1
  simp only [stage,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at start
  obtain ⟨⟨⟨⟨⟨⟨ticks,_⟩,empty⟩,ready⟩,copy⟩,site⟩,_⟩ := start
  have high : 69 < v.ctrl.ticks := by rw [ticks];decide
  simp only [Cycle.extra,empty,high,decide_true,ready,copy,site,use,guard]
  rfl

#print axioms override
#print axioms opening
#print axioms finished
#print axioms advanced
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Growth
