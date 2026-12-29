import HostLocalReplayEntry

/-! Check a finite tree of local control decisions before lifting a given
    ordinary execution. Test both arms at every conditional, independently
    of the values and inputs used by the successful run. -/
namespace Makoto.S1.HostLive.LocalReplay
open Schema Raw Full
set_option autoImplicit false
set_option maxHeartbeats 3500000

def directions : Spine Window → List Bool
  | .block w :: _ => match machine.fetch w with
    | some (⟨.If ..,_,_⟩,_) => [false,true]
    | _ => [false]
  | _ => []

def tree (p : Schema.Program) (b : Budget) : Nat → Config Window → Bool
  | 0,_ => false
  | n+1,c =>
    localAt p c.live.stack && (Machine.VC.markedAt machine p c.live.stack).isNone &&
    !(directions c.live.stack).isEmpty &&
    (directions c.live.stack).all fun x =>
      let e := Raw.step machine p b {condition := x} c
      if e.status = .running then tree p b n e.state else true

variable {p : Schema.Program} {f : Func} {b : Budget} {n : Nat} {c : Config Window}
  {s : Calls.State} {d : Calls.Change} {out : Answer Window Calls.State Full.Value}

private theorem next (allowed : localAt p c.live.stack = true)
    (nonempty : (directions c.live.stack).isEmpty = false)
    (ok : effectAt machine Calls.engine p f s c.live.stack = .ok d) :
    ∃ x ∈ directions c.live.stack, Raw.step machine p b {condition := x} c =
      Raw.step machine p b d.advice c := by
  cases stack : c.live.stack with
  | nil => rw [stack] at nonempty; contradiction
  | cons a k =>
    cases a with
    | loop => rw [stack] at nonempty; contradiction
    | block w =>
      simp only [stack,localAt,effectAt,Raw.step,dispatch,directions] at allowed ok ⊢
      cases found : machine.fetch w with
      | none =>
        rw [found] at ok
        cases ok
        exact ⟨false,by simp,rfl⟩
      | some pair =>
        obtain ⟨⟨stmt,site,sp⟩,tail⟩ := pair
        rw [found] at ok allowed
        have listed := (Calls.performed ok).2
        cases stmt <;> simp only [Listed,Option.map_some,Option.getD_some,plain] at listed allowed <;>
          try contradiction
        case If =>
          obtain ⟨x,h⟩ := listed
          exact ⟨x,by cases x <;> simp,by rw [h]⟩
        all_goals
          obtain ⟨x,h⟩ := listed
          refine ⟨false,by simp,?_⟩
          rw [h]
          first | rfl | cases ‹Callee› <;> rfl

theorem fromDrive (checked : tree p b n c = true)
    (ran : drive machine Calls.engine p f b n c s = .success out) :
    replay p f b n c s = some ⟨out.history.map (·.live),out.value,out.state.ticks⟩ := by
  induction n generalizing c s out with
  | zero => contradiction
  | succ n ih =>
    simp only [tree,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true] at checked
    obtain ⟨⟨⟨allowed,clear⟩,nonempty⟩,all⟩ := checked
    rw [drive] at ran
    rw [replay,allowed,Option.isNone_iff_eq_none.mp clear]
    simp only [Bool.not_true,Option.isSome_none,Bool.false_or]
    split at ran <;> try contradiction
    rename_i room
    rw [if_neg room]
    split at ran <;> try contradiction
    rename_i change act
    rw [act]
    split at ran <;> try contradiction
    rename_i shaped
    have shape : Calls.shape p change.data = true := shaped
    simp only [shape,Bool.not_true,Bool.false_eq_true,ite_false]
    dsimp only at ran
    split at ran <;> try contradiction
    · rename_i running none
      obtain ⟨x,mem,eq⟩ := next (c := c) (b := b) allowed nonempty act
      have later := all x mem
      simp only [eq,running,ite_true] at later
      rw [running,none]
      cases event : drive machine Calls.engine p f b n
          (Raw.step machine p b change.advice c).state change.data with
      | rejected => rw [event] at ran; contradiction
      | success t =>
        rw [event] at ran
        cases ran
        rw [ih later event]
        rfl
    · rename_i v returned value
      split at ran <;> try contradiction
      rename_i done
      have finished : Calls.finish p change.data v = true := done
      rw [returned,value]
      cases ran
      simp [finished]

#print axioms fromDrive
end Makoto.S1.HostLive.LocalReplay
