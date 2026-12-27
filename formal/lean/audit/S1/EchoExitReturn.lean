import EchoExitClock

/-! The closing path can also be entered with the closure activation
    still saved. Its final return resumes the original caller. -/
namespace Makoto.S1.HostLive.EchoExit
open Schema Raw
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {p : Schema.Program} {f : Func} {s up : Config Window} {b b' : Budget}
  {t : Nat} {a : Advice} {xs : List Advice} {drops : List Nat}

theorem nestedPath (ok : EchoClose.path p f b s xs = some (drops,t))
    (room : b.steps ≤ b'.steps) (up : Config Window) :
    run machine p (Nesting.budget up b') (Nesting.lift false up s) xs =
      (.running,Nesting.resume up t) := by
  have move (a : Advice) (c : Config Window) (go : follows (Raw.step machine p b a c)) :
      Raw.step machine p (Nesting.budget up b') a (Nesting.lift false up c) =
        Nesting.event false up (Raw.step machine p b a c) := by
    have shift := stepLater (n := 0) (b' := b') go (by simpa using room)
    have same : Raw.step machine p b' a c = Raw.step machine p b a c := by
      simpa [event,later] using shift
    rw [Nesting.step,same]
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
      rw [run,move _ _ (.inr done)]
      simp [Nesting.event,ret,continuing,run]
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
      rw [run,move _ _ (.inl going)]
      simp only [Nesting.event,stay,continuing,if_true]
      exact ih loop

def wake (parent : Int) := decide (parent ≠ 0)

def exits (c : Config Window) (cost : Nat) (out : Status × Config Window) : Prop :=
  out.2.ticks = c.ticks + cost ∧
  match c.saved with
  | [] => out.1 = .returned
  | f :: rest => out.1 = .running ∧ out.2.live = f ∧ out.2.saved = rest

theorem finishPath {x : EchoLockStep.Point} {z : Config Window}
    (close : EchoClose.Control p f x.body) (fid : z.live.fid = 7) (ordinary : z.live.unlock = false)
    (position : z.live.stack = [.block ⟨x.body,4⟩]) (fresh : z.live.waited = false)
    (parent : Int) (room : z.ticks + EchoClose.cost (wake parent) ≤ b.steps)
    (depth : z.saved.length ≤ b.depth) :
    exits z (EchoClose.cost (wake parent))
      (run machine p b z (EchoClose.choicesFor (wake parent))) := by
  have path := close.ran (wake parent)
  rcases z with ⟨⟨id,stack,waited,unlock⟩,saved,n⟩
  change id = 7 at fid
  change unlock = false at ordinary
  change stack = _ at position
  change waited = false at fresh
  subst id unlock stack waited
  cases saved with
  | nil =>
    obtain ⟨out,done,clock⟩ := closePath (n := n) (b' := b) path room
    change run machine p b ⟨⟨7,[.block ⟨x.body,4⟩],false,false⟩,[],n⟩ _ = _ at done
    rw [done]
    exact ⟨clock,rfl⟩
  | cons frame rest =>
    let up : Config Window := ⟨frame,rest,n⟩
    let left := Budget.mk (b.steps - n) (b.depth - (rest.length+1))
    have enough : EchoClose.cost (wake parent) ≤ left.steps := by
      change n + _ ≤ _ at room
      change _ ≤ b.steps - n
      omega
    have size : Nesting.budget up left = b := by
      change n + _ ≤ _ at room
      change rest.length + 1 ≤ b.depth at depth
      simp [Nesting.budget,up,left,Nat.add_sub_of_le (by omega : n ≤ b.steps),
        Nat.sub_add_cancel depth]
    have done := nestedPath (b' := left) path enough up
    rw [size] at done
    change run machine p b ⟨⟨7,[.block ⟨x.body,4⟩],false,false⟩,frame::rest,n⟩ _ = _ at done
    rw [done]
    exact ⟨rfl,rfl,rfl,rfl⟩

#print axioms finishPath
end Makoto.S1.HostLive.EchoExit
