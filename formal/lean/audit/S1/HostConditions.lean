import HostWP

/-! Verification conditions for the mixed call engine. Generate from
    the current Core cursor, stack, store and world. The conditions
    quantify over host post-states without taking an oracle as input. -/
namespace Makoto.S1.HostLive.Machine.VC
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

variable {C : Type} {obs : Obs} {p : Schema.Program} {f g : Func} {k : StmtKind}
  {m : Calls.State} {a : Site} {w u : Effects.World} {b : Raw.Budget} {n : Nat}
  {cur : Raw.Cursor C} {c : Raw.Config C} {Q : Machine.Goal C} {limit : Bool}

abbrev Continue (C : Type) := Raw.Config C → Calls.State → Effects.World → Prop

def accept (limit : Bool) (Q : Machine.Goal C) : Result C obs → Prop
  | .success out => Q out.state out.memory.calls out.memory.world out.value
  | .rejected why .. => why = .limit ∧ limit = true

def all (cur : Raw.Cursor C) (p : Schema.Program) (f : Func) (obs : Obs)
    (b : Raw.Budget) (limit : Bool) (Q : Machine.Goal C) (n : Nat) : Continue C :=
  fun c m w => ∀ tape, accept limit Q (drive cur (engine obs) p f b n c ⟨m,w,tape⟩)

def markedAt (cur : Raw.Cursor C) (p : Schema.Program) : Raw.Spine C → Option StmtKind
  | .block x :: _ => do
    let (stmt,_) ← cur.fetch x
    if marked p stmt.kind then some stmt.kind else none
  | _ => none

def follow (cur : Raw.Cursor C) (p : Schema.Program) (b : Raw.Budget) (limit : Bool)
    (Q : Machine.Goal C) (later : Continue C) (c : Raw.Config C) (w : Effects.World) :
    X Calls.Change → Prop
  | .error why => why = .limit ∧ limit = true
  | .ok d =>
    let e := Raw.step cur p b d.advice c
    Calls.shape p d.data = true ∧
      match e.status,d.result with
      | .running,none => later e.state d.data w
      | .returned,some v => Calls.finish p d.data v = true ∧ Q e.state d.data w v
      | _,_ => False

def step (cur : Raw.Cursor C) (p : Schema.Program) (f : Func) (obs : Obs)
    (b : Raw.Budget) (limit : Bool) (Q : Machine.Goal C) (later : Continue C) : Continue C :=
  fun c m w =>
    if spent cur b c then limit = true else
    let next := follow cur p b limit Q later c
    match markedAt cur p c.live.stack with
    | none => next w (effectAt cur Calls.engine p f m c.live.stack)
    | some op =>
      match check p m op with
      | none => False
      | some (_,site) => ∀ out u, HostLive.Post obs site m.live.store w out u →
        next u (.ok {data := put m out})

/-- False requires a return within both budgets. True allows a resource
    limit and still rejects invalid stores, faults and stuck control. -/
def generate (cur : Raw.Cursor C) (p : Schema.Program) (f : Func) (obs : Obs)
    (b : Raw.Budget) (limit : Bool) (Q : Machine.Goal C) : Nat → Continue C
  | 0 => fun _ _ _ => limit = true
  | n+1 => step cur p f obs b limit Q (generate cur p f obs b limit Q n)

theorem unmarked {s : Raw.Spine C} (ok : markedAt cur p s = none) : Plain cur p s := by
  cases s with
  | nil => trivial
  | cons top rest =>
    cases top with
    | loop => trivial
    | block x =>
      intro stmt y found
      simp [markedAt,found] at ok
      exact ok

theorem markedHere {s : Raw.Spine C} {rs : Tape obs}
    (ok : markedAt cur p s = some k) :
    marked p k = true ∧ effectAt cur (engine obs) p f ⟨m,w,rs⟩ s = perform p ⟨m,w,rs⟩ k := by
  cases s with
  | nil => contradiction
  | cons top rest =>
    cases top with
    | loop => contradiction
    | block x =>
      cases found : cur.fetch x with
      | none => simp [markedAt,found] at ok
      | some pair =>
        obtain ⟨stmt,y⟩ := pair
        cases tag : marked p stmt.kind <;> simp [markedAt,found,tag] at ok
        subst k
        rw [effectAt,found]
        exact ⟨tag,rfl⟩

theorem total : all cur p f obs b false Q n c m w ↔ WP cur p f obs b n c m w Q := by
  apply forall_congr'
  intro tape
  cases drive cur (engine obs) p f b n c ⟨m,w,tape⟩ <;> simp [accept,Returns]

end Makoto.S1.HostLive.Machine.VC
