import GateEntryTop

/-! With fixed stack depth, a smaller step or fuel budget can stop
    a successful execution only at the resource limit. The observation
    ignores the bookkeeping trace but retains all returned memory. -/
namespace Makoto.S1.GateRaw.Entry
open Schema Raw.Full HostLive
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

abbrev Post (obs : Obs) := Machine.Memory obs → Raw.Full.Value → Prop

def Safe {obs : Obs} {C : Type} (Q : Post obs) : Machine.Result C obs → Prop
  | .success out => Q out.memory out.value
  | .rejected why .. => why = .limit

variable {p : Schema.Program} {f g h : Func} {sp gp mp : Spans} {x : Int}
  {obs : Obs} {w : World} {tape : Machine.Tape obs}

variable {Q R : Post obs} {c z : Cursor} {s t : Machine.Memory obs}
  {adv : Raw.Advice} {n steps fuel depth : Nat} {b : Raw.Budget}

theorem Safe.imp {r : Machine.Result Raw.Block obs} (ok : Safe Q r)
    (more : ∀ m v, Q m v → R m v) : Safe R r := by
  cases r with
  | rejected => exact ok
  | success out => exact more out.memory out.value ok

private theorem sameAct (op : Raw.Op) (s : Cursor) (x y k : Nat) :
    Raw.act Raw.source ⟨x,k⟩ s op = Raw.act Raw.source ⟨y,k⟩ s op := by
  cases op <;> rfl

theorem sameControl {x y k : Nat}
    (left : spent Raw.source ⟨x,k⟩ c = false) (right : spent Raw.source ⟨y,k⟩ c = false)
    (p : Schema.Program) (adv : Raw.Advice) :
    Raw.step Raw.source p ⟨x,k⟩ adv c = Raw.step Raw.source p ⟨y,k⟩ adv c := by
  unfold spent at left right
  unfold Raw.step
  cases top : c.live.stack with
  | nil => rfl
  | cons head tail =>
    rw [top] at left right
    cases head with
    | block xs =>
      cases xs with
      | nil => rfl
      | cons stmt xs =>
        have lt : ¬ x ≤ c.ticks := of_decide_eq_false left
        have rt : ¬ y ≤ c.ticks := of_decide_eq_false right
        simp only [Raw.dispatch,Raw.source,Raw.uncons,Raw.fetch,show ¬ c.ticks+1 > x by omega,
          show ¬ c.ticks+1 > y by omega,ite_false]
        split
        · rfl
        · exact sameAct _ _ _ _ _
    | loop l phase first =>
      cases phase <;> try rfl
      have lt : ¬ x ≤ c.ticks := of_decide_eq_false left
      have rt : ¬ y ≤ c.ticks := of_decide_eq_false right
      simp only [Raw.dispatch,Raw.phaseStep,show ¬ c.ticks+1 > x by omega,
        show ¬ c.ticks+1 > y by omega,ite_false]

private theorem pushed {r : Machine.Result Raw.Block obs} (d : Machine.Change obs) (ok : Safe Q r) :
    Safe Q (r.before d) := by cases r <;> exact ok

def Check {obs : Obs} (depth : Nat) (p : Schema.Program) (h : Func) (n : Nat) (Q : Post obs) (c : Cursor)
    (s : Machine.Memory obs) : Prop :=
  ∀ steps fuel, fuel ≤ n → Safe Q (drive Raw.source (Machine.engine obs) p h ⟨steps,depth⟩ fuel c s)

theorem advance (eff : effectAt Raw.source (Machine.engine obs) p h s c.live.stack =
      .ok {data := t,advice := adv})
    (shape : Calls.shape p t.calls = true)
    (size : b.depth = depth)
    (ctrl : (Raw.step Raw.source p b adv c).status = .running ∧
      (Raw.step Raw.source p b adv c).state = z)
    (ok : Check depth p h n Q z t) : Check depth p h (n+1) Q c s := by
  obtain ⟨k,depth'⟩ := b
  change depth' = depth at size
  subst depth'
  intro steps fuel limit
  cases fuel with
  | zero => rfl
  | succ fuel =>
    have fine : (Machine.engine obs).shape p h t = true := shape
    rw [drive]
    by_cases used : spent Raw.source ⟨steps,depth⟩ c = true
    · simp only [used,ite_true]; rfl
    have room := Bool.eq_false_iff.mpr used
    have same := sameControl room (unspent (.inl ctrl.1)) p adv
    simp only [room,Bool.false_eq_true,ite_false,eff,fine,ite_true,same,ctrl.1,ctrl.2]
    exact pushed _ (ok steps fuel (by omega))

theorem keep (ok : Check depth p h (n+1) Q c s) : Check depth p h n Q c s :=
  fun steps fuel small => ok steps fuel (Nat.le_succ_of_le small)

theorem fromRun {out : Drive.Output Raw.Block obs}
    (ran : drive Raw.source (Machine.engine obs) p h ⟨steps,depth⟩ n c s = .success out)
    (post : Q out.memory out.value) (cap : Nat) : Check depth p h cap Q c s := by
  induction n generalizing c s out cap with
  | zero => contradiction
  | succ n ih =>
    rw [drive] at ran
    dsimp only at ran
    split at ran <;> try contradiction
    rename_i available
    split at ran <;> try contradiction
    rename_i d eff
    split at ran <;> try contradiction
    rename_i valid
    intro k l room
    cases l with
    | zero => rfl
    | succ l =>
      rw [drive]
      by_cases used : spent Raw.source ⟨k,depth⟩ c = true
      · simp only [used,ite_true]; rfl
      have free := Bool.eq_false_iff.mpr used
      have same := sameControl free (Bool.eq_false_iff.mpr available) p d.advice
      simp only [free,Bool.false_eq_true,ite_false,eff,valid,ite_true,same]
      split at ran <;> try contradiction
      · rename_i ctrl result
        cases next : drive Raw.source (Machine.engine obs) p h ⟨steps,depth⟩ n
            (Raw.step Raw.source p ⟨steps,depth⟩ d.advice c).state d.data with
        | rejected => rw [next] at ran; contradiction
        | success q =>
          rw [next] at ran
          cases ran
          exact pushed _ (ih next post l k l (Nat.le_refl _))
      · rename_i v ctrl result
        split at ran <;> try contradiction
        rename_i final
        cases ran
        simp only [final,ite_true]
        exact post

end Makoto.S1.GateRaw.Entry
