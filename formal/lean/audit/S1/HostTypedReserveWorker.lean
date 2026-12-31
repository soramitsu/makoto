import HostTypedReserveRun
namespace Makoto.S1.Cooperative.Network.Typed
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {obs : HostLive.Machine.Obs} {p : Schema.Program} {a : HostBox.Request obs}
    {out : Raw.Full.Answer Raw.Window (HostBox.Memory obs) Raw.Full.Value}

def ReserveWorker (p : Schema.Program) (a : HostBox.Request obs)
    (out : Raw.Full.Answer Raw.Window (HostBox.Memory obs) Raw.Full.Value) :=
  ∀ (codes : Codes Raw.Full.Value) (x : System Raw.Window Raw.Full.Value),
    x.pool.stop = .live → x.pool.locks = [] →
    x.stack x.pool.current.id = Raw.beginAt Raw.machine p a.fid →
    let y := run Raw.machine p {a.budget with steps := a.budget.steps + x.pool.spent} codes x
      (supply Raw.Full.unit out.value out.choices)
    y.pool = Network.finish codes {x.pool with spent := out.state.ticks + x.pool.spent} out.value ∧
    y.pool.stop ≠ .invalid ∧ y.stack x.pool.current.id = none ∧
    (∀ i, i ≠ x.pool.current.id → y.stack i = x.stack i)

theorem reserveWorker
    (localOps : ∀ f, Local Raw.machine (HostReserve.engine obs a.oracle) p f)
    (ok : HostReserve.enter p a = .success out) : ReserveWorker p a out := by
  intro codes x live clear fresh
  obtain ⟨f,q,m,_,hit,_,done⟩ := reserveOpened ok
  have zero : q.ticks = 0 := by
    simp only [Raw.beginAt,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at hit
    obtain ⟨_,_,_,_,rfl⟩ := hit
    rfl
  have law := HostReserve.lawful obs a.oracle
  have nonempty := (playback law (localOps f) done codes x.pool.seed Raw.Full.unit).1
  have ne : supply Raw.Full.unit out.value out.choices ≠ [] := by
    intro bad
    have len := supplyLength Raw.Full.unit out.value out.choices
    rw [bad] at len
    exact nonempty (List.length_eq_zero_iff.mp len.symm)
  have exec := segment law (localOps f) (shift done x.pool.spent) codes x.pool x.stack
    Raw.Full.unit live
  simp only [zero,Nat.zero_add] at exec
  dsimp only
  rw [resume codes _ ne live (fresh.trans hit),exec]
  let charged := {x.pool with spent := out.state.ticks + x.pool.spent}
  refine ⟨rfl,?_,by simp [finished],fun i other => ?_⟩
  · intro bad
    exact ((Registry.LockStack.workerInvalid (c := codes) (s := charged)
      live out.value).mp bad).2 clear
  · simp [finished,other]

#print axioms reserveWorker
end Makoto.S1.Cooperative.Network.Typed
