import HostTaskMutexDriver

/-! Derive every lock transfer and the live-pool ownership theorem.
    Neither task creates, drops or stores any external references
    during the callback. Repeated references count with multiplicity. -/
namespace Makoto.S1.HostReserve.VC.Scheduled.Mutex
open Raw.Full.SharedHeap Raw.Full.SharedHeap.Schedule HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

variable {A : Type} {obs : Obs} {p : Schema.Program} {x : A} {I : A → Prop}
  {left right : List (Callback A)} {xs ys : List Nat} {s : Raw.Full.SharedHeap.State}

def view (xs ys : List Nat) (obs : Obs) :
    Raw.Full.SharedHeap.Schedule.View (Pc A) (Payload A obs) where
  stack
    | .start | .fork _ | .parent _ none _ | .done => xs ++ ys
    | .parent _ (some _) _ => xs
    | .child .. => ys
    | .bad => []
  result
    | .worker => ys
    | .completed => xs ++ ys
    | _ => []

variable [DecidableEq (Payload A obs)]

theorem transfers :
    Owners.Obligations (view xs ys obs) (driver x left right obs) (invariant I obs) 0 := by
  constructor
  · intro tag pc act legal cmd r s i valid good live
    cases pc with
    | start =>
      cases cmd
      exact ⟨_,Balance.refl good (xs ++ ys)⟩
    | fork =>
      cases cmd
      exact ⟨⟨_,Balance.refl good (xs ++ ys)⟩,⟨_,Balance.refl good (xs ++ ys)⟩⟩
    | parent j worker todo =>
      cases todo with
      | nil =>
        cases worker with
        | none =>
          cases cmd
          exact fun _ => ⟨_,Balance.refl good (xs ++ ys)⟩
        | some id =>
          cases cmd
          intro v hit
          have done : (invariant I obs).result 1 v := (valid.tasks.2 _ _ hit).2.2
          cases v with
          | worker => exact ⟨_,Balance.refl good (xs ++ ys)⟩
          | _ => contradiction
      | cons =>
        cases cmd
        apply preserve good
        cases worker <;> exact fun _ _ _ _ _ _ => .refl _
    | child j todo =>
      cases todo with
      | nil =>
        cases cmd
        exact fun _ => ⟨_,Balance.refl good ys⟩
      | cons =>
        cases cmd
        exact preserve good (fun _ _ _ _ _ _ => .refl _)
    | done =>
      cases cmd
      exact fun _ => ⟨_,Balance.refl good (xs ++ ys)⟩
    | bad => contradiction
  · intro tag pc ans resume
    exact False.elim resume.1

def Verified (p : Schema.Program) (obs : Obs) (I : A → Prop) (x : A)
    (left right : List (Callback A)) (xs ys : List Nat) (s : Raw.Full.SharedHeap.State)
    [DecidableEq (Payload A obs)] : Prop :=
  let D := driver x left right obs
  let S := invariant I obs
  Checked (Owners.lift (view xs ys obs)) (machine p D) (spec p D S)
    (rights S.permits) 0 (.task .start) s ∧
  Tasks.Bound.finishes (machine p D) (S.result 0) (left.length + right.length + 5)
    (Tasks.initial 0 (.task .start))

theorem checked (init : I x) (l : safe I left) (r : safe I right)
    (good : Good s) (refs : s.refs.Perm (xs ++ ys)) :
    Verified p obs I x left right xs ys s := by
  have ok := Owners.checked (p := p) (D := driver x left right obs)
    (root := 0) (q := Pc.start) (obligations init l r) (transfers (xs := xs) (ys := ys))
    rfl (fun _ h => h) good refs
  exact ⟨ok,ok.bounded (localBound sufficient)⟩

theorem Verified.pool (ok : Verified p obs I x left right xs ys s)
    {r : Tasks.Pool (Frame (Pc A)) (Payload A obs)}
    (trace : Tasks.Reachable (machine p (driver x left right obs))
      (Tasks.initial 0 (.task .start)) (.running r)) :
    liveContract (Owners.lift (view xs ys obs)) s r ∧
    ∀ j c, r.cells.read j = some c → c.tag = 2 ∧ ∃ v, c.value = .value v ∧ I v := by
  obtain ⟨valid,_,live⟩ := ok.1.correct trace
  exact ⟨live,fun j c hit => (valid.cells.2 j c hit).2⟩

#print axioms transfers
#print axioms checked
#print axioms Verified.pool
end Makoto.S1.HostReserve.VC.Scheduled.Mutex
