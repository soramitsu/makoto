import HostHeapDepthCall
import HostHeapStepBudget

/-! Raising all three allowances preserves a successful ordinary call
    including nested calls. Only the unused stack space changes in
    each memory of the execution. -/
namespace Makoto.S1.Raw.Full.Calls.More
open Schema HostReserve.VC.Depth
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4700000

variable {C : Type} {cur : Cursor C} {p : Schema.Program} {f : Func}
  {c : Config C} {s : State} {k n : Nat} {d : Change} {a : Advice}
  {b u : Budget} {out : Answer C State Full.Value}

theorem effects {ls : Spine C} (ok : effectAt cur Calls.engine p f s ls = .ok d) :
    effectAt cur Calls.engine p f (boost k s) ls = .ok (lifted k d) := by
  have track : Tracks (lifted k) (effectAt cur Calls.engine p f s ls)
      (effectAt cur Calls.engine p f (boost k s) ls) := by
    match ls with
    | [] => exact .inr rfl
    | .loop _ phase _ :: _ =>
      cases phase <;> first | exact .inr rfl | exact HostReserve.VC.Depth.branch
    | .block x :: _ =>
      rw [effectAt,effectAt]
      cases cur.fetch x with
      | none => exact .inr rfl
      | some pair =>
        obtain ⟨stmt,next⟩ := pair
        exact HostReserve.VC.Depth.perform
  rw [ok] at track
  exact track.resolve_left (by simp)

def proceeded (x : Status) : Prop := x = .running ∨ x = .returned

theorem sameDepth (deeper : b.depth ≤ u.depth) (steps : b.steps = u.steps)
    (go : proceeded (Raw.step cur p b a c).status) :
    Raw.step cur p u a c = Raw.step cur p b a c := by
  unfold Raw.step at go ⊢
  cases stack : c.live.stack with
  | nil => rfl
  | cons top tail =>
    rw [stack] at go
    cases top with
    | loop l phase first => cases phase <;> simp only [dispatch,phaseStep,steps]
    | block x =>
      simp only [dispatch] at go ⊢
      cases found : cur.fetch x with
      | none => rfl
      | some pair =>
        obtain ⟨stmt,next⟩ := pair
        rw [found] at go
        simp only [fetch,steps] at go ⊢
        split <;> try rfl
        split <;> try rfl
        rename_i unlocked time
        rw [if_neg unlocked,if_neg time] at go
        cases op : plan p a stmt <;> try rfl
        rw [op] at go
        simp only [act] at go ⊢
        split at go
        · rcases go with h|h <;> contradiction
        next room =>
          rw [if_neg (by omega),if_neg room]

theorem same (deeper : b.depth ≤ u.depth) (longer : b.steps ≤ u.steps)
    (room : spent cur b c = false) (go : proceeded (Raw.step cur p b a c).status) :
    Raw.step cur p u a c = Raw.step cur p b a c := by
  let mid := {b with steps := u.steps}
  have e := StepBudget.same (p := p) (a := a) (b := mid) longer rfl room
  rw [e] at go ⊢
  exact sameDepth deeper rfl go

def widened (k : Nat) (o : Answer C State Full.Value) : Answer C State Full.Value :=
  {o with memory := boost k o.memory,history := o.history.map (boost k)}

theorem execute (deeper : b.depth ≤ u.depth) (longer : b.steps ≤ u.steps)
    (ran : drive cur Calls.engine p f b n c s = .success out) (extra k : Nat) :
    drive cur Calls.engine p f u (extra+n) c (boost k s) = .success (widened k out) := by
  induction n generalizing c s out with
  | zero => contradiction
  | succ n ih =>
    rw [drive] at ran
    rw [Nat.add_succ,drive]
    cases time : spent cur b c with
    | true =>
      rw [if_pos time] at ran
      contradiction
    | false =>
      rw [if_neg (by simp [time])] at ran
      rw [if_neg (by simp [StepBudget.available longer time])]
      cases hit : effectAt cur Calls.engine p f s c.live.stack with
      | error =>
        rw [hit] at ran
        contradiction
      | ok d =>
        rw [hit] at ran
        rw [effects (k := k) hit]
        have shape : Calls.engine.shape p f (boost k d.data) = Calls.engine.shape p f d.data := rfl
        have done (v : Full.Value) :
            Calls.engine.finish p f (boost k d.data) v = Calls.engine.finish p f d.data v := rfl
        simp only [lifted,shape,done]
        simp only at ran
        split at ran <;> try contradiction
        rename_i ready
        rw [if_pos ready]
        have go : proceeded (Raw.step cur p b d.advice c).status := by
          cases status : (Raw.step cur p b d.advice c).status <;> first
            | exact .inl rfl | exact .inr rfl | rw [status] at ran; contradiction
        rw [same deeper longer time go]
        cases status : (Raw.step cur p b d.advice c).status <;> cases ret : d.result <;>
          rw [status,ret] at ran <;> try contradiction
        · cases tail : drive cur Calls.engine p f b n (Raw.step cur p b d.advice c).state d.data with
          | rejected =>
            rw [tail] at ran
            contradiction
          | success answer =>
            rw [tail] at ran
            cases ran
            rw [ih tail]
            rfl
        · simp only at ran
          split at ran <;> try contradiction
          rename_i finish
          cases ran
          simp only [finish,if_true]
          rfl

variable {i m : Nat} {args : List Full.Value} {input : Oracle} {x y : Good}

theorem larger (deeper : b.depth ≤ u.depth) (longer : b.steps ≤ u.steps)
    (fuel : n ≤ m) (ran : enter p i args b n input = .success x) :
    enter p i args u m input = .success (widened (u.depth-b.depth) x) := by
  obtain ⟨f,c,t,⟨depth,index,start,_,prep⟩,go⟩ := opened ran
  have more := execute deeper longer go (m-n) (u.depth-b.depth)
  have initial : boost (u.depth-b.depth) (boot f i t b input) = boot f i t u input := by
    simp [boot,boost]
    omega
  rw [initial,show m-n+n = m by omega] at more
  simpa only [enter,if_neg (by omega : u.depth ≠ 0),index,start,prep] using more

theorem unique (ran : enter p i args b n input = .success x)
    (other : enter p i args u m input = .success y) :
    x.value = y.value ∧ x.memory.input = y.memory.input ∧ x.state = y.state ∧
      x.memory.live = y.memory.live ∧ x.memory.saved = y.memory.saved ∧ x.choices = y.choices ∧
      x.history.map (·.live) = y.history.map (·.live) := by
  let high : Budget := ⟨max b.steps u.steps,max b.depth u.depth⟩
  have left := larger (u := high) (Nat.le_max_left ..) (Nat.le_max_left ..)
    (Nat.le_max_left n m) ran
  have right := larger (u := high) (Nat.le_max_right ..) (Nat.le_max_right ..)
    (Nat.le_max_right n m) other
  have eq := Outcome.success.inj (left.symm.trans right)
  exact ⟨congrArg (·.value) eq,congrArg (·.memory.input) eq,congrArg (·.state) eq,
    congrArg (·.memory.live) eq,congrArg (·.memory.saved) eq,congrArg (·.choices) eq,
    by simpa only [widened,List.map_map,Function.comp_def,boost] using
      congrArg (fun o => o.history.map (·.live)) eq⟩

#print axioms larger
#print axioms unique
#print axioms execute
#print axioms effects
#print axioms same
end Makoto.S1.Raw.Full.Calls.More
