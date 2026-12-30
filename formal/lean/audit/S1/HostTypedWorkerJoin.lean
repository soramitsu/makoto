import HostTypedWorkerContracts
namespace Makoto.S1.Cooperative.Network.Typed
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {C S U E V : Type} {cur : Raw.Cursor C} {p : Schema.Program} {f : Func}
    {b : Raw.Budget} {eng : Raw.Full.Engine S U E} {cfg : Raw.Config C}
    {s : S} {d : Raw.Full.Reply S U} {n : Nat}

variable {fid : Nat} {args : List Raw.Full.Value} {input : Raw.Full.Calls.Oracle}
    {out : Raw.Full.Calls.Good}

def joined (s : Pool U) (parent : Meta U) (value : U) : Pool U :=
  {s with
    current := {parent with wait := .ready, wake := none}, rest := [],
    log := (parent.id,.data value)::s.log}

theorem soleJoiner (codes : Codes U) (s : Pool U) (parent : Meta U) (value : U)
    (workerId : s.current.id ≠ 1) (clear : s.locks = [])
    (rest : s.rest = [⟨parent,()⟩]) (wait : parent.wait = .join s.current.id)
    (unfinished : parent.result = none) : finish codes s value = joined s parent value := by
  simp [finish,workerId,rest,wait,replace,Meta.woken,schedule,clear,pick,ready,unfinished,
    parked,record,answer,joined,clock]

/-- The only peer waits on the active worker. Its exact store of
    control frames survives and the reply contains the typed value. -/
theorem delivers (ok : Raw.Full.Calls.enter p fid args b n input = .success out)
    (codes : Codes Raw.Full.Value) (x : System Raw.Window Raw.Full.Value) (parent : Meta Raw.Full.Value)
    (live : x.pool.stop = .live) (clear : x.pool.locks = [])
    (fresh : x.stack x.pool.current.id = Raw.beginAt Raw.machine p fid)
    (workerId : x.pool.current.id ≠ 1) (distinct : parent.id ≠ x.pool.current.id)
    (rest : x.pool.rest = [⟨parent,()⟩]) (wait : parent.wait = .join x.pool.current.id)
    (unfinished : parent.result = none) :
    let y := run Raw.machine p {b with steps := b.steps + x.pool.spent} codes x
      (supply Raw.Full.unit out.value out.choices)
    y.pool = joined {x.pool with spent := out.state.ticks + x.pool.spent} parent out.value ∧
    y.stack x.pool.current.id = none ∧ y.stack parent.id = x.stack parent.id := by
  obtain ⟨eq,_,gone,peers⟩ := stored ok codes x live clear fresh
  exact ⟨eq.trans (soleJoiner codes _ parent out.value workerId clear rest wait unfinished),
    gone,peers _ distinct⟩

/-- Obtain the join result from the package contract, without a
    supplied successful execution or any advice from the caller. -/
theorem joinedContract [Raw.Full.Goal.Meaning] (valid : Contracts.Correct p)
    {code : Raw.Block} (index : p.fns[fid]? = some f) (body : f.body = some code)
    (good : Raw.Full.Static.Admissible p f args)
    (pre : Raw.Full.Goal.Requires p f args) (total : f.mayDiverge = false)
    (oracle : Raw.Full.Calls.Oracle) :
    ∃ bound : Nat, ∃ out : Raw.Full.Calls.Good,
      Raw.Full.Goal.Promises p f args out.memory.live.store out.value ∧
      ∀ (b : Raw.Budget) (n : Nat), bound ≤ b.depth → bound ≤ b.steps → bound ≤ n →
        Raw.Full.Calls.enter p fid args b n oracle =
          .success (Raw.Full.Calls.More.widened (b.depth - bound) out) ∧
        ∀ (codes : Codes Raw.Full.Value) (x : System Raw.Window Raw.Full.Value)
          (parent : Meta Raw.Full.Value),
          x.pool.stop = .live → x.pool.locks = [] →
          x.stack x.pool.current.id = Raw.beginAt Raw.machine p fid →
          x.pool.current.id ≠ 1 → parent.id ≠ x.pool.current.id →
          x.pool.rest = [⟨parent,()⟩] → parent.wait = .join x.pool.current.id →
          parent.result = none →
          let y := run Raw.machine p {b with steps := b.steps + x.pool.spent} codes x
            (supply Raw.Full.unit out.value out.choices)
          y.pool = joined {x.pool with spent := out.state.ticks + x.pool.spent} parent out.value ∧
          y.stack x.pool.current.id = none ∧ y.stack parent.id = x.stack parent.id := by
  obtain ⟨bound,answer,post,wide⟩ := valid.stable index body good pre total oracle
  refine ⟨bound,answer,post,?_⟩
  intro budget fuel depth steps enough
  have done := (wide budget fuel depth steps enough).1
  have wake := delivers done
  exact ⟨done,wake⟩

#print axioms soleJoiner
#print axioms delivers
#print axioms joinedContract
end Makoto.S1.Cooperative.Network.Typed
