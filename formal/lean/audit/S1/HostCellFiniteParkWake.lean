import HostCellFinitePark

/-! Two possible orders of a single worker notification and a single
    no-deadline park. The cooperative thread retains the actual store,
    destination and post-call control while blocked. Cancellation and
    timeout codes are parameters and never selected on these paths. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Park
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

open EchoWake (statusOf)

inductive Order where
  | permitFirst
  | parkFirst

def codes (cancel timeout : Int) : Cooperative.Codes Raw.Full.Value :=
  ⟨number 0 .I64,number cancel .I64,number timeout .I64⟩

/-- The saved caller is stopped just before writing slot 48. -/
inductive Destination where
  | saved (u : Start) (c : WorkerTurn.Config)
  | returned (u : Start)
  | invalid

abbrev Thread := Cooperative.Thread Destination Raw.Full.Value

def respond : Destination → Raw.Full.Value → Destination
  | .saved u c,v => match install u c v with
    | some q => .returned q
    | none => .invalid
  | _,_ => .invalid

def initial : Cooperative.Meta Raw.Full.Value := {id := 1}

def play (p : Schema.Program) (b : Raw.Budget) (u q : Start) (now : Nat)
    (cancel timeout : Int) (order : Order) : Option Thread := do
  let results := codes cancel timeout
  match order with
  | .permitFirst =>
    let credit ← Wake.deliver p q results initial
    let c ← park p b u
    let (m,some value) := Cooperative.park results now Cooperative.never credit | none
    return ⟨m,respond (.saved u c) value⟩
  | .parkFirst =>
    let c ← park p b u
    let (waiting,none) := Cooperative.park results now Cooperative.never initial | none
    let awake ← Wake.deliver p q results waiting
    return Cooperative.resume respond ⟨awake,.saved u c⟩

variable {p : Schema.Program} {b : Raw.Budget} {f : Func} {g a u q : Start}
    {frame : S1.Frame}

/-- The worker supplies either a permit or a pending wake value.
    A pending wake is consumed once. Neither case retains a permit. -/
structure Delivery (p : Schema.Program) (b : Raw.Budget) (u q : Start)
    (now : Nat) (cancel timeout : Int) : Prop where
  before : Wake.deliver p q (codes cancel timeout) initial = some {initial with permit := true}
  immediate : Cooperative.park (codes cancel timeout) now Cooperative.never {initial with permit := true} =
    (initial,some (number 0 .I64))
  blocked : Cooperative.park (codes cancel timeout) now Cooperative.never initial =
    ({initial with wait := .park none},none)
  after : Wake.deliver p q (codes cancel timeout) {initial with wait := .park none} =
    some {initial with wake := some (number 0 .I64)}
  result : ∀ order, play p b u q now cancel timeout order =
    some ⟨initial,.returned (resume p b u)⟩
  consumed : Cooperative.resume respond
      ⟨{initial with wake := some (number 0 .I64)},
        .saved u (Raw.step Raw.machine p b {switches := true} u.ctrl).state⟩ =
      ⟨initial,.returned (resume p b u)⟩
  stable : Cooperative.resume respond ⟨initial,.returned (resume p b u)⟩ =
      ⟨initial,.returned (resume p b u)⟩

theorem complete (cut : Detach.Cutoff p f g 0 a u) (tag : declaration p = true)
    (free : hole u 48 = true) (room : 129 ≤ b.steps)
    (worker : Wake.exit p q = some (1,frame)) (now : Nat) (cancel timeout : Int) :
    Delivery p b u q now cancel timeout := by
  let c := codes cancel timeout
  have early : Wake.deliver p q c initial = some {initial with permit := true} :=
    (Wake.posted worker c (.park false) 1).1
  have credit : Cooperative.park c now Cooperative.never {initial with permit := true} =
      (initial,some (number 0 .I64)) := (EchoWake.sleeping c now).2
  have sleep : Cooperative.park c now Cooperative.never initial =
      ({initial with wait := .park none},none) := (EchoWake.sleeping c now).1
  have late : Wake.deliver p q c {initial with wait := .park none} =
      some {initial with wake := some (number 0 .I64)} :=
    (Wake.posted worker c .waiting 1).1
  have step := (switched cut tag free room).2.2
  have saved := (installed free p b).1
  have once : Cooperative.resume respond
      ⟨{initial with wake := some (number 0 .I64)},
        .saved u (Raw.step Raw.machine p b {switches := true} u.ctrl).state⟩ =
      ⟨initial,.returned (resume p b u)⟩ := by
    simp only [Cooperative.resume,respond,saved]
    rfl
  refine ⟨early,credit,sleep,late,?_,once,rfl⟩
  dsimp only [c] at early credit sleep late
  intro order
  cases order with
  | permitFirst =>
    simp only [play,early,step,credit,Option.bind_eq_bind,Option.bind_some,respond,saved]
    rfl
  | parkFirst =>
    simp only [play,step,sleep,late,Option.bind_eq_bind,Option.bind_some,once]
    rfl

#print axioms complete
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Park
