import HostTaskBytes

/-! Execute a supplied scheduling decision. A blocked join or missing
    task yields no step. Worker completion is reaped by the join. -/
namespace Makoto.S1.HostReserve.VC.Scheduled.Pair
open Schema Raw.Full HostLive HostBox
open Tasks.Rights
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

variable {p : Schema.Program} {obs : Obs} {left right : Input} {x y : Answer}
  {parent child : Answer → Prop}

abbrev Stack := Frame Pc
abbrev Pool (obs : Obs) := Tasks.Pool Stack (Payload obs)
abbrev Run (obs : Obs) := Tasks.State Stack (Payload obs) Raw.Full.Fault

structure Decision (obs : Obs) where
  id : Nat
  spawn : Bool
  offer : Payload obs

def fire (r : Pool obs) (d : Decision obs) (t : Tasks.Tag) :
    Tasks.Action Stack (Payload obs) Raw.Full.Fault → Option (Run obs)
  | .next q => some (.running (r.resume d.id t q))
  | .host _ k => some (.running (r.resume d.id t (k d.offer)))
  | .fault why => some (.fault why)
  | .ret v =>
    if d.id = Tasks.mainId then some (.exit v) else
      some (.running {r with tasks := r.tasks.put d.id (some (.done t v))})
  | .spawn tag child k =>
    if d.spawn then
      let parent := r.resume d.id t (k (some r.tasks.next))
      some (.running {r with tasks := parent.tasks.push (.live tag child)})
    else some (.running (r.resume d.id t (k none)))
  | .join j tag k =>
    match r.tasks.read j with
    | some (.done t' v) =>
      if t' = tag then
        some (.running {r with tasks := (r.resume d.id t (k v)).tasks.put j none})
      else none
    | _ => none
  | _ => none

def tick (p : Schema.Program) (left right : Input) (r : Pool obs) (d : Decision obs) : Option (Run obs) :=
  match r.tasks.read d.id with
  | some (.live t q) => fire r d t (dispatch p (driver left right obs) q)
  | _ => none

def permits (v : Payload obs) : Tasks.Action Stack (Payload obs) Raw.Full.Fault → Prop
  | .host ok _ => ok v
  | _ => True

theorem admissible (q : Stack) (v : Payload obs) : permits v (dispatch p (driver left right obs) q) := by
  cases q with
  | task pc => cases pc <;> trivial
  | active _ _ _ n =>
    cases n
    · trivial
    rw [dispatch]
    split <;> trivial
  | _ => trivial

variable [DecidableEq (Payload obs)] {d : Decision obs} {r : Pool obs} {t : Tasks.Tag}
  {out : Run obs} {a : Tasks.Action Stack (Payload obs) Raw.Full.Fault}

theorem fires (allow : permits d.offer a) (hit : fire r d t a = some out) :
    Tasks.Fire (machine p (driver left right obs)) r d.id t a out := by
  cases a <;> rw [fire] at hit <;> try contradiction
  case next => cases hit; exact .next
  case host => cases hit; exact .host allow
  case fault => cases hit; exact .fault
  case ret =>
    split at hit <;> cases hit
    · exact .exit (by assumption)
    · exact .finish (by assumption)
  case spawn =>
    split at hit <;> cases hit
    · exact .spawnYes
    · exact .spawnNo
  case join =>
    split at hit <;> try contradiction
    rename_i tag v done
    split at hit <;> try contradiction
    rename_i eq
    subst tag
    cases hit
    exact .join done

theorem steps (hit : tick p left right r d = some out) :
    Tasks.Step (machine p (driver left right obs)) (.running r) out := by
  unfold tick at hit
  split at hit <;> try contradiction
  rename_i tag q active
  exact .schedule active (fires (admissible q d.offer) hit)

def run (p : Schema.Program) (left right : Input) :
    List (Decision obs) → Run obs → Run obs
  | [],s => s
  | d :: ds,.running r =>
    run p left right ds ((tick p left right r d).getD (.running r))
  | _ :: _,s => s

theorem follows (ds : List (Decision obs)) (s : Run obs) :
    Tasks.Reachable (machine p (driver left right obs)) s (run p left right ds s) := by
  suffices ∀ mid, Tasks.Reachable (machine p (driver left right obs)) s mid →
      Tasks.Reachable (machine p (driver left right obs)) s (run p left right ds mid) from
    this s .refl
  induction ds with
  | nil => exact fun _ h => h
  | cons d ds ih =>
    intro mid reach
    cases mid with
    | exit | fault => exact reach
    | running r =>
      rw [run]
      apply ih
      cases hit : tick p left right r d with
      | none => exact reach
      | some out => exact .step reach (steps hit)

#print axioms follows
end Makoto.S1.HostReserve.VC.Scheduled.Pair
