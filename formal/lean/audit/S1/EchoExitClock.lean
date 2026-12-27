import EchoExitControl

/-! Move an accepted close path to the worker's accumulated clock. An
    ordinary call would carry a different mark and cannot occur here. -/
namespace Makoto.S1.HostLive.EchoExit
open Schema Raw
set_option autoImplicit false
set_option maxHeartbeats 3500000

def later (n : Nat) (s : Config Window) : Config Window := {s with ticks := n + s.ticks}
def event (n : Nat) (e : Event Window) : Event Window := {e with state := later n e.state}
def follows (e : Event Window) := EchoClose.stays e = true ∨ EchoClose.returned e = true

variable {p : Schema.Program} {f : Func} {s : Config Window} {b b' : Budget}
  {n t : Nat} {a : Advice} {xs : List Advice} {drops : List Nat}

private theorem action (op : Raw.Op) (go : follows (act machine b s op)) :
    act machine b' (later n s) op = event n (act machine b s op) := by
  cases op <;> try rfl
  case jump i mode => simp [act,later]; split <;> rfl
  case call _ _ fold _ =>
    simp only [act] at go
    split at go <;> simp [follows,EchoClose.stays,EchoClose.returned] at go
    cases fold <;> contradiction
  case ret => cases saved : s.saved <;> simp [act,later,saved,event]

theorem stepLater (go : follows (Raw.step machine p b a s))
    (room : n + b.steps ≤ b'.steps) :
    Raw.step machine p b' a (later n s) = event n (Raw.step machine p b a s) := by
  rw [Raw.step] at go ⊢
  rw [Raw.step]
  have stack : (later n s).live.stack = s.live.stack := rfl
  rw [stack]
  cases top : s.live.stack <;> rw [top] at go
  case nil => rfl
  case cons h tail =>
    cases h with
    | loop l phase flag =>
      rw [dispatch] at go
      rw [dispatch,dispatch]
      cases phase
      · simp only [phaseStep] at go ⊢
        split at go
        · simp [follows,EchoClose.stays,EchoClose.returned,stop] at go
        rename_i within
        rw [if_neg within,if_neg (show ¬ (later n s).ticks + 1 > b'.steps by
          change ¬ n + s.ticks + 1 > b'.steps; omega)]
        rfl
      · simp only [phaseStep]; split <;> try rfl
        split <;> rfl
      · rfl
    | block w =>
      rw [dispatch] at go
      rw [dispatch,dispatch]
      cases hit : machine.fetch w <;> rw [hit] at go
      case none => rfl
      case some pair =>
        obtain ⟨stmt,next⟩ := pair
        simp only [fetch] at go ⊢
        have wait : (later n s).live.waited = s.live.waited := rfl
        rw [wait]
        split at go
        · rename_i paused; rw [if_pos paused,if_pos paused]; rfl
        rename_i running
        rw [if_neg running,if_neg running]
        split at go
        · simp [follows,EchoClose.stays,EchoClose.returned,stop] at go
        rename_i within
        rw [if_neg within,if_neg (show ¬ (later n s).ticks + 1 > b'.steps by
          change ¬ n + s.ticks + 1 > b'.steps; omega)]
        exact action _ go

theorem closePath (ok : EchoClose.path p f b s xs = some (drops,t)) (room : n + b.steps ≤ b'.steps) :
    ∃ out, run machine p b' (later n s) xs = (.returned,out) ∧ out.ticks = n+t := by
  induction xs generalizing s drops with
  | nil => contradiction
  | cons a xs ih =>
    cases xs with
    | nil =>
      simp only [EchoClose.path] at ok
      split at ok <;> try contradiction
      rename_i done
      cases ok
      have ret : (Raw.step machine p b a s).status = .returned := by
        unfold EchoClose.returned at done
        split at done <;> try contradiction
        assumption
      exact ⟨later n (Raw.step machine p b a s).state,by simp [run,stepLater (.inr done) room,event,ret,continuing],rfl⟩
    | cons next tail =>
      simp only [EchoClose.path] at ok
      split at ok <;> try contradiction
      rename_i going
      obtain ⟨⟨ds,n'⟩,loop,eq⟩ := Option.map_eq_some_iff.mp ok
      cases eq
      have stay : (Raw.step machine p b a s).status = .running := by
        unfold EchoClose.stays at going
        split at going <;> try contradiction
        all_goals assumption
      rw [run,stepLater (.inl going) room]
      simp only [event,stay,continuing,if_true]
      exact ih loop

#print axioms closePath
end Makoto.S1.HostLive.EchoExit
