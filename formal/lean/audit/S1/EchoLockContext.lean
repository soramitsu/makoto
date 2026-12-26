import EchoLockCore

/-! Lift a root control execution into a locked call with a suspended
    caller. The budgets count the prior caller ticks and its full depth.
    On return the lock activation switches back to the advanced caller. -/
namespace Makoto.S1.EchoLock.Context
open Schema
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000

variable {C : Type} (cur : Raw.Cursor C) (p : Schema.Program) (b : Raw.Budget)
  (a : Raw.Advice) (up s : Raw.Config C)

def budget (up : Raw.Config C) (b : Raw.Budget) : Raw.Budget :=
  ⟨up.ticks + b.steps,b.depth + (up.saved.length+1)⟩

def locked (frame : Raw.Frame C) (tail : List (Raw.Frame C)) : Raw.Frame C :=
  {frame with unlock := if tail.isEmpty then true else frame.unlock}

/-- Change only the bottom activation's return mode. -/
def saved (up : Raw.Config C) : List (Raw.Frame C) → List (Raw.Frame C)
  | [] => up.live :: up.saved
  | x::xs => locked x xs :: saved up xs

def lift (up s : Raw.Config C) : Raw.Config C :=
  ⟨locked s.live s.saved,saved up s.saved,up.ticks + s.ticks⟩

def resume (up : Raw.Config C) (ticks : Nat) : Raw.Config C :=
  {up with ticks := up.ticks + ticks}

def event (up : Raw.Config C) (e : Raw.Event C) : Raw.Event C :=
  match e.status with
  | .returned => ⟨e.mark,.switched,resume up e.state.ticks⟩
  | _ => ⟨e.mark,e.status,lift up e.state⟩

theorem savedLength (xs : List (Raw.Frame C)) :
    (saved up xs).length = xs.length + (up.saved.length+1) := by
  induction xs with
  | nil => simp [saved]
  | cons x xs ih => simp [saved,ih]; omega

private theorem call (fid : Nat) (lock fold : Bool) (code : Raw.Block) :
    Raw.act cur (budget up b) (lift up s) (.call fid lock fold code) =
      event up (Raw.act cur b s (.call fid lock fold code)) := by
  have same : ((lift up s).saved.length + 1 ≥ (budget up b).depth) ↔
      (s.saved.length+1 ≥ b.depth) := by
    simp only [lift,budget,savedLength]; omega
  simp only [Raw.act,same]
  split <;> rfl

theorem act (op : Raw.Op) :
    Raw.act cur (budget up b) (lift up s) op = event up (Raw.act cur b s op) := by
  cases op <;> try rfl
  case jump d leave =>
    rw [Raw.act,Raw.act]
    change (match Raw.unwind leave d s.live.stack with
      | .ok k => Raw.moving (if leave then .brk else .cont) (lift up s) k
      | .error why => ⟨if leave then .brk else .cont,.abort why,lift up s⟩) = _
    cases Raw.unwind leave d s.live.stack <;> rfl
  case call fid lock fold code => exact call cur b up s fid lock fold code
  case ret =>
    obtain ⟨live,xs,ticks⟩ := s
    cases xs with
    | nil => rfl
    | cons caller more =>
      obtain ⟨fid,k,waited,unlock⟩ := live
      cases unlock <;> rfl

theorem fetch (tail : Raw.Spine C) (code : Option (Stmt × C)) :
    Raw.fetch cur p (budget up b) a (lift up s) tail code =
      event up (Raw.fetch cur p b a s tail code) := by
  cases code with
  | none => rfl
  | some pair =>
    obtain ⟨stmt,next⟩ := pair
    have waiting : (lift up s).live.waited = s.live.waited := rfl
    have ticks : (lift up s).ticks+1 > (budget up b).steps ↔ s.ticks+1 > b.steps := by
      simp [lift,budget,Nat.add_assoc]
    simp only [Raw.fetch,waiting,ticks]
    split <;> try rfl
    split <;> try rfl
    exact act cur b up ⟨{s.live with stack := .block next :: tail,waited := false},s.saved,s.ticks+1⟩ (Raw.plan p a stmt)

theorem phase (tail : Raw.Spine C) (l : Raw.Loop) (ph : Raw.Phase) :
    Raw.phaseStep cur (budget up b) a (lift up s) tail l ph =
      event up (Raw.phaseStep cur b a s tail l ph) := by
  cases ph with
  | top =>
    have ticks : (lift up s).ticks+1 > (budget up b).steps ↔ s.ticks+1 > b.steps := by
      simp [lift,budget,Nat.add_assoc]
    simp only [Raw.phaseStep,ticks]
    split <;> rfl
  | body => rfl
  | head =>
    simp only [Raw.phaseStep]
    split <;> try rfl
    split <;> rfl

/-- The suspension and unlock transformation is a homomorphism of
    single control transitions, including nested calls and failures. -/
theorem step :
    Raw.step cur p (budget up b) a (lift up s) = event up (Raw.step cur p b a s) := by
  have stack : (lift up s).live.stack = s.live.stack := rfl
  rw [Raw.step,Raw.step,stack]
  cases s.live.stack with
  | nil => rfl
  | cons head tail =>
    cases head with
    | block code => exact fetch cur p b a up s tail (cur.fetch code)
    | loop l ph _ => exact phase cur b a up s tail l ph

end Makoto.S1.EchoLock.Context
