import HostTypedForkEntry
namespace Makoto.S1.Cooperative.Network.Typed.Fork
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

open Raw.Full
variable {C : Type} {cur : Raw.Cursor C} {p : Schema.Program} {b : Raw.Budget}
    {cfg last : Raw.Config C} {x : System C Raw.Full.Value} {f : Func}
    {s t : Calls.State} {tr : Spawn.Transfer} {h : Rejoin.Handle} {id n : Nat}
    {codes : Codes Raw.Full.Value}

variable {mid : Raw.Config C} {m : Calls.State} {k dst : Nat}

variable {x : System Raw.Window Raw.Full.Value} {cfg mid last : Raw.Config Raw.Window}
    {out : Calls.Good} {fuel : Nat}

variable {start : Raw.Config Raw.Window} {parent : Calls.Good}
    {j i fid : Nat} {args : List Raw.Full.Value} {store : Store} {seed : Seed}
    {input : Calls.Oracle} {bs : List UInt8}

/-- Replay a finite ordinary prefix from the actual initial store. -/
def walk (p : Schema.Program) (f : Func) (b : Raw.Budget) :
    Nat → Raw.Config Raw.Window → Calls.State → Option (Raw.Config Raw.Window × Calls.State)
  | 0,q,st => some (q,st)
  | i+1,q,st => do
    let .ok d := effectAt Raw.machine Calls.engine p f st q.live.stack | none
    let e := Raw.step Raw.machine p b d.advice q
    guard (Calls.shape p d.data && decide (e.status = .running ∧ d.result = none))
    walk p f b i e.state d.data

theorem walked (ok : walk p f b i start s = some (cfg,t)) :
    Raw.Full.Live Raw.machine Calls.engine p f b i start s cfg t := by
  induction i generalizing start s with
  | zero =>
    simp only [walk,Option.some.injEq,Prod.mk.injEq] at ok
    obtain ⟨rfl,rfl⟩ := ok
    exact .here _ _
  | succ i ih =>
    rw [walk] at ok
    split at ok <;> try contradiction
    rename_i d effect
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
      Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨_,⟨shape,step,result⟩,more⟩ := ok
    exact .more ⟨effect,shape,step,result⟩ (ih more)

structure Sizes where
  prefixSteps : Nat
  beforeArm : Nat
  beforeJoin : Nat
  workerFuel : Nat
  afterFuel : Nat

structure JoinResults where
  worker : Calls.Good
  parent : Calls.Good

def close (p : Schema.Program) (b : Raw.Budget) (f : Func) (sizes : Sizes)
    (tr : Spawn.Transfer) (last : Raw.Config Raw.Window) (t : Calls.State) (dst : Nat) :
    Option JoinResults := do
  let .success worker := Calls.enter p tr.fid tr.args (leftOver b last)
    sizes.workerFuel t.input | none
  let .success parent := Raw.Full.drive Raw.machine Calls.engine p f b sizes.afterFuel
    (awake p b last worker.state.ticks) (Rejoin.write t dst worker) | none
  return ⟨worker,parent⟩

variable {sizes : Sizes} {result : JoinResults}

theorem closed (ok : close p b f sizes tr last t dst = some result) :
    Calls.enter p tr.fid tr.args (leftOver b last) sizes.workerFuel t.input =
      .success result.worker ∧
    Raw.Full.drive Raw.machine Calls.engine p f b sizes.afterFuel
      (awake p b last result.worker.state.ticks) (Rejoin.write t dst result.worker) =
        .success result.parent := by
  unfold close at ok
  split at ok <;> try contradiction
  rename_i worker run
  split at ok <;> try contradiction
  rename_i parent endRun
  cases Option.some.inj ok
  exact ⟨run,endRun⟩

#print axioms walked
#print axioms closed
end Makoto.S1.Cooperative.Network.Typed.Fork
