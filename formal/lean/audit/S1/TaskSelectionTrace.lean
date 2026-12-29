import TaskSelectionTick

/-! Every accepted trace consumes exactly its supplied decisions,
    including the last one. Nothing executes after an exit or fault.
    An unsuccessful selection cannot silently shorten the trace. -/
namespace Makoto.S1.Tasks.Selection.Terminal
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

variable {Q V F : Type} {m : Machine Q V F} {r u : Pool Q V} {i tag : Nat}
    {a : Action Q V F} {out : State Q V F}

variable [DecidableEq V] {fromState : State Q V F} {resp : Response V F}

variable {xs ys : List (Decision V F)} {mid : State Q V F} {d : Decision V F}

def play (m : Machine Q V F) (s : State Q V F) :
    List (Decision V F) → Option (State Q V F)
  | [] => some s
  | d::ds => (runOne m s d).bind fun t => play m t ds

def Allowed (m : Machine Q V F) (s : State Q V F) : List (Decision V F) → Prop
  | [] => True
  | d::ds => Valid m s d ∧ ∀ t, runOne m s d = some t → Allowed m t ds

def Replay (m : Machine Q V F) (s : State Q V F) (xs : List (Decision V F)) (t : State Q V F) :=
  Allowed m s xs ∧ play m s xs = some t

theorem empty : Replay m fromState [] out ↔ fromState = out := by
  simp [Replay,Allowed,play]

theorem cons : Replay m fromState (d::xs) out ↔
    Valid m fromState d ∧ ∃ v, runOne m fromState d = some v ∧ Replay m v xs out := by
  unfold Replay
  cases h : runOne m fromState d <;> simp [Allowed,play,h,and_assoc]

theorem joins (left : Replay m fromState xs mid) (right : Replay m mid ys out) :
    Replay m fromState (xs ++ ys) out := by
  induction xs generalizing fromState with
  | nil => cases empty.mp left; exact right
  | cons d xs ih =>
    obtain ⟨ok,t,go,tail⟩ := cons.mp left
    exact cons.mpr ⟨ok,t,go,ih tail⟩

theorem path (ok : Replay m fromState xs out) : Reachable m fromState out := by
  suffices ∀ start, Reachable m start fromState → Reachable m start out from this _ .refl
  induction xs generalizing fromState with
  | nil => cases empty.mp ok; exact fun _ h => h
  | cons d xs ih =>
    obtain ⟨valid,t,move,tail⟩ := cons.mp ok
    exact fun start before => ih tail start (.step before (tick.mpr ⟨d,valid,move⟩))

theorem exactReplay : Reachable m fromState out ↔ ∃ xs, Replay m fromState xs out := by
  constructor
  · intro ok
    induction ok with
    | refl => exact ⟨[],empty.mpr rfl⟩
    | step _ go ih =>
      obtain ⟨ds,prefixOk⟩ := ih
      obtain ⟨d,valid,move⟩ := tick.mp go
      exact ⟨ds ++ [d],joins prefixOk (cons.mpr ⟨valid,_,move,empty.mpr rfl⟩)⟩
  · rintro ⟨xs,replay⟩
    exact path replay

#print axioms cons
#print axioms joins
#print axioms path
#print axioms exactReplay

end Makoto.S1.Tasks.Selection.Terminal
