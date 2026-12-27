import RawStep

/-! Execute a standalone control run inside a caller. The bottom
    activation returns normally or releases the caller's lock.
    The caller contributes its full stack depth and tick count. -/
namespace Makoto.S1.Raw.Nesting
open Schema
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000

variable {C : Type} (cur : Raw.Cursor C) (p : Schema.Program) (b : Raw.Budget)
  (a : Raw.Advice) (up s : Raw.Config C)

def budget (up : Raw.Config C) (b : Raw.Budget) : Raw.Budget :=
  ⟨up.ticks + b.steps,b.depth + (up.saved.length+1)⟩

variable (release : Bool)

def locked (frame : Raw.Frame C) (tail : List (Raw.Frame C)) : Raw.Frame C :=
  {frame with unlock := if tail.isEmpty then release else frame.unlock}

/-- Change only the bottom activation's return mode. -/
def saved (up : Raw.Config C) : List (Raw.Frame C) → List (Raw.Frame C)
  | [] => up.live :: up.saved
  | x::xs => locked release x xs :: saved up xs

def lift (up s : Raw.Config C) : Raw.Config C :=
  ⟨locked release s.live s.saved,saved release up s.saved,up.ticks + s.ticks⟩

def resume (up : Raw.Config C) (ticks : Nat) : Raw.Config C :=
  {up with ticks := up.ticks + ticks}

def event (up : Raw.Config C) (e : Raw.Event C) : Raw.Event C :=
  match e.status with
  | .returned => ⟨e.mark,if release then .switched else .running,resume up e.state.ticks⟩
  | _ => ⟨e.mark,e.status,lift release up e.state⟩

theorem savedLength (xs : List (Raw.Frame C)) :
    (saved release up xs).length = xs.length + (up.saved.length+1) := by
  induction xs with
  | nil => simp [saved]
  | cons x xs ih => simp [saved,ih]; omega

private theorem call (fid : Nat) (lock fold : Bool) (code : Raw.Block) :
    Raw.act cur (budget up b) (lift release up s) (.call fid lock fold code) =
      event release up (Raw.act cur b s (.call fid lock fold code)) := by
  have same : ((lift release up s).saved.length + 1 ≥ (budget up b).depth) ↔
      (s.saved.length+1 ≥ b.depth) := by
    simp only [lift,budget,savedLength]; omega
  simp only [Raw.act,same]
  split <;> rfl

theorem act (op : Raw.Op) :
    Raw.act cur (budget up b) (lift release up s) op = event release up (Raw.act cur b s op) := by
  cases op <;> try rfl
  case jump d leave =>
    rw [Raw.act,Raw.act]
    change (match Raw.unwind leave d s.live.stack with
      | .ok k => Raw.moving (if leave then .brk else .cont) (lift release up s) k
      | .error why => ⟨if leave then .brk else .cont,.abort why,lift release up s⟩) = _
    cases Raw.unwind leave d s.live.stack <;> rfl
  case call fid lock fold code => exact call cur b up s release fid lock fold code
  case ret =>
    obtain ⟨live,xs,ticks⟩ := s
    cases xs with
    | nil => rfl
    | cons caller more =>
      obtain ⟨fid,k,waited,unlock⟩ := live
      cases unlock <;> rfl

theorem fetch (tail : Raw.Spine C) (code : Option (Stmt × C)) :
    Raw.fetch cur p (budget up b) a (lift release up s) tail code =
      event release up (Raw.fetch cur p b a s tail code) := by
  cases code with
  | none => rfl
  | some pair =>
    obtain ⟨stmt,next⟩ := pair
    have waiting : (lift release up s).live.waited = s.live.waited := rfl
    have ticks : (lift release up s).ticks+1 > (budget up b).steps ↔ s.ticks+1 > b.steps := by
      simp [lift,budget,Nat.add_assoc]
    simp only [Raw.fetch,waiting,ticks]
    split <;> try rfl
    split <;> try rfl
    exact act cur b up ⟨{s.live with stack := .block next :: tail,waited := false},s.saved,s.ticks+1⟩ release (Raw.plan p a stmt)

theorem phase (tail : Raw.Spine C) (l : Raw.Loop) (ph : Raw.Phase) :
    Raw.phaseStep cur (budget up b) a (lift release up s) tail l ph =
      event release up (Raw.phaseStep cur b a s tail l ph) := by
  cases ph with
  | top =>
    have ticks : (lift release up s).ticks+1 > (budget up b).steps ↔ s.ticks+1 > b.steps := by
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
    Raw.step cur p (budget up b) a (lift release up s) = event release up (Raw.step cur p b a s) := by
  have stack : (lift release up s).live.stack = s.live.stack := rfl
  rw [Raw.step,Raw.step,stack]
  cases s.live.stack with
  | nil => rfl
  | cons head tail =>
    cases head with
    | block code => exact fetch cur p b a up s release tail (cur.fetch code)
    | loop l ph _ => exact phase cur b a up s release tail l ph

end Makoto.S1.Raw.Nesting
