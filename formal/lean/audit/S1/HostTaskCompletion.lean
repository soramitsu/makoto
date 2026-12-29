import HostTaskSource

/-! Complete a supplied prefix by selecting enabled tasks. Disabled
    choices consume no transition allowance. The witness contains
    actual executable decisions and can start with either fork answer. -/
namespace Makoto.S1.HostReserve.VC.Scheduled.Pair.Source
open Schema Raw.Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 3000000

variable {p : Schema.Program} {obs : Obs} {a b : Input}
  {r : Pool obs} {i t : Nat} {out : Run obs}

def supported : Tasks.Action Stack (Payload obs) Raw.Full.Fault → Prop
  | .next .. | .host .. | .fault .. | .ret .. | .spawn .. | .join .. => True
  | _ => False

theorem actions (q : Stack) : supported (dispatch p (driver a b obs) q) := by
  cases q with
  | task pc => cases pc <;> trivial
  | active _ _ _ n =>
    cases n
    · trivial
    rw [dispatch]
    split <;> trivial
  | _ => trivial

variable [DecidableEq (Payload obs)]

theorem encode {act : Tasks.Action Stack (Payload obs) Raw.Full.Fault}
    (kind : supported act)
    (go : Tasks.Fire (machine p (driver a b obs)) r i t act out) :
    ∃ d : Decision obs, d.id = i ∧ fire r d t act = some out := by
  cases go <;> try contradiction
  case next => exact ⟨⟨i,false,.result .limit⟩,rfl,rfl⟩
  case host x _ => exact ⟨⟨i,false,x⟩,rfl,rfl⟩
  case fault => exact ⟨⟨i,false,.result .limit⟩,rfl,rfl⟩
  case exit h => exact ⟨⟨i,false,.result .limit⟩,rfl,by simp [fire,h]⟩
  case finish h => exact ⟨⟨i,false,.result .limit⟩,rfl,by simp [fire,h]⟩
  case spawnNo => exact ⟨⟨i,false,.result .limit⟩,rfl,rfl⟩
  case spawnYes => exact ⟨⟨i,true,.result .limit⟩,rfl,rfl⟩
  case join h => exact ⟨⟨i,false,.result .limit⟩,rfl,by simp [fire,h]⟩

theorem selected (move : Tasks.Step (machine p (driver a b obs)) (.running r) out) :
    ∃ d : Decision obs, tick p a b r d = some out := by
  cases move with
  | schedule active go =>
    obtain ⟨d,eq,hit⟩ := encode (actions _) go
    exact ⟨d,by rw [tick,eq,active]; exact hit⟩

open Tasks.Bound
theorem finishPath {test : Payload obs → Prop} {n : Nat}
    (ok : finishes (machine p (driver a b obs)) test n out) :
    ∃ (ds : List (Decision obs)), ∃ v, ds.length ≤ n ∧ count p a b ds out = ds.length ∧
      run p a b ds out = .exit v ∧ test v := by
  induction n generalizing out with
  | zero =>
    cases out with
    | exit v => exact ⟨[],v,Nat.le_refl _,rfl,rfl,ok⟩
    | _ => contradiction
  | succ n ih =>
    cases out with
    | exit v => exact ⟨[],v,Nat.zero_le _,rfl,rfl,ok⟩
    | fault => contradiction
    | running r =>
      obtain ⟨⟨s,move⟩,all⟩ := ok
      obtain ⟨d,hit⟩ := selected move
      obtain ⟨ds,v,size,paid,endAt,good⟩ := ih (all _ move)
      exact ⟨d::ds,v,Nat.succ_le_succ size,by simp [count,hit,paid],by simp [run,hit,endAt],good⟩

def ends (p : Schema.Program) (obs : Obs) (a b : Input) (l r : Answer → Prop)
    (prior : List (Decision obs)) :=
    let start := Tasks.initial 0 (.task .fork)
    let now := run p a b prior start
    ∃ (ds : List (Decision obs)), ∃ x y,
      count p a b prior start + ds.length ≤ ceiling a b ∧
      count p a b ds now = ds.length ∧ run p a b ds now = .exit (.done x y) ∧
      l x ∧ ∀ v, y = some v → r v

theorem completePrefix {l r : Answer → Prop}
    (ok : finishes (machine p (driver a b obs)) ((invariant l r obs).result 0)
      (ceiling a b) (Tasks.initial 0 (.task .fork)))
    (prior : List (Decision obs)) : ends p obs a b l r prior := by
  obtain ⟨spent,left⟩ := measured prior ok
  obtain ⟨ds,v,size,paid,endAt,good⟩ := finishPath left
  cases v with
  | offer => contradiction
  | result => exact False.elim (by have : 0 = 1 := good.1; contradiction)
  | done x y => exact ⟨ds,x,y,by omega,paid,endAt,good.2⟩

variable [Raw.Full.Goal.Meaning] {f g : Func}

theorem fundedPair (ok : ∀ next, Package.AllGoals p next)
    (left : Entry p f a) (right : Entry p g b)
    (lt : f.mayDiverge = false) (rt : g.mayDiverge = false) :
    ∃ d t, ∀ z : Raw.Budget, 0 < z.depth → d ≤ z.depth → t ≤ z.steps →
      ∀ n m, Bound.threshold z ≤ n → Bound.threshold z ≤ m →
      let x := funded a z n
      let y := funded b z m
      ∀ prior : List (Decision obs), ends p obs x y (accepts p f x false) (accepts p g y false) prior := by
  obtain ⟨da,ta,one⟩ := total (ok _) left lt
  obtain ⟨db,tb,two⟩ := total (ok _) right rt
  refine ⟨max da db,max ta tb,?_⟩
  intro z pos depth time n m hi hj
  dsimp only
  intro prior
  exact completePrefix (complete (one z pos (by omega) (by omega) n hi obs)
    (two z pos (by omega) (by omega) m hj obs)) prior

theorem gate {bs : List UInt8} (verified : GateRaw.Bundle.Depth.verify bs = true) :
    ∃ p, (∀ q, Raw.Represents bs q ↔ q = p) ∧
      ∀ first second : Gate.Limits, 0 < first.budget.depth → 0 < second.budget.depth →
        ∀ prior : List (Decision obs), ends p obs (Gate.job first 6) (Gate.job second 5)
          (Gate.accepts obs first 6) (Gate.accepts obs second 5) prior := by
  obtain ⟨p,unique,_,proved⟩ := Gate.bounded (obs := obs) verified
  exact ⟨p,unique,fun first second pos deep prior =>
    completePrefix (proved first second pos deep).2 prior⟩

end Makoto.S1.HostReserve.VC.Scheduled.Pair.Source
