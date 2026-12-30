import HostTypedSpawnSite

/-! Join preserves the split ownership ledger. At child completion there
    are no owners left in its active slots. The result and its retired
    identities, together with the residual parent, account for the entire
    original stack exactly once. -/
namespace Makoto.S1.Cooperative.Network.Typed.Spawn
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

variable {C : Type} {cur : Raw.Cursor C} {p : Schema.Program} {cfg : Raw.Config C}
    {s : Calls.State} {tr : Transfer} {out : Calls.Good} {b : Raw.Budget}
    {n : Nat} {oracle : Calls.Oracle}

structure Accounted (p : Schema.Program) (s : Calls.State) (tr : Transfer)
    (out : Calls.Good) : Prop where
  live : out.value.live = true
  typed : fits p false 64 tr.fn.ret out.value = true
  cleared : Calls.engine.owned out.memory = []
  owners : (Calls.engine.books tr.parent ++ (out.value.owners ++ Calls.engine.gone out.memory)).Perm
    (Calls.engine.books s)
  distinct : (Calls.engine.books tr.parent ++ (out.value.owners ++ Calls.engine.gone out.memory)).Nodup
  separate : ∀ k ∈ out.value.owners ++ Calls.engine.gone out.memory, k ∉ aliases tr.parent

theorem accounted (h : Site cur p cfg s tr)
    (ok : Calls.enter p tr.fid tr.args b n oracle = .success out) : Accounted p s tr out := by
  obtain ⟨live,typed,owners,_⟩ := h.child.returned ok
  have empty : Calls.engine.owned out.memory = [] := by
    obtain ⟨f,_,_,_,begins,_,final,_,_,_,_,_,_,gone,_⟩ := Calls.ensured ok
    cases Option.some.inj (h.index.symm.trans begins.2.1)
    rw [final]
    simpa only [Calls.engine,Calls.State.acts,Calls.Act.ids,Calls.boot,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,h.child.views,h.child.loans] using gone
  rw [Engine.books,empty,List.append_nil] at owners
  have exactOwners := ((List.Perm.refl (Calls.engine.books tr.parent)).append owners).trans
    h.parent.owners
  exact ⟨live,typed,empty,exactOwners,exactOwners.nodup_iff.mpr h.before.2,
    fun k mem => h.parent.aliases k (owners.mem_iff.mp mem)⟩

/-- The caller supplies the program contracts and the callee's precondition.
    The child arguments, trace, final value and all stores come from execution. -/
theorem joined [Goal.Meaning] (ok : atSite cur p cfg s = some tr) (valid : Contracts.Correct p)
    (pre : Goal.Requires p tr.fn tr.args) (total : tr.fn.mayDiverge = false)
    (oracle : Calls.Oracle) :
    ∃ bound : Nat, ∃ out : Calls.Good,
      Goal.Promises p tr.fn tr.args out.memory.live.store out.value ∧
      ∀ (b : Raw.Budget) (n : Nat), bound ≤ b.depth → bound ≤ b.steps → bound ≤ n →
        let wide := Calls.More.widened (b.depth - bound) out
        Calls.enter p tr.fid tr.args b n oracle = .success wide ∧ Accounted p s tr wide ∧
        ∀ (codes : Codes Raw.Full.Value) (x : System Raw.Window Raw.Full.Value)
          (parent : Meta Raw.Full.Value),
          x.pool.stop = .live → x.pool.locks = [] →
          x.stack x.pool.current.id = Raw.beginAt Raw.machine p tr.fid →
          x.pool.current.id ≠ 1 → parent.id ≠ x.pool.current.id →
          x.pool.rest = [⟨parent,()⟩] → parent.wait = .join x.pool.current.id →
          parent.result = none →
          let y := run Raw.machine p {b with steps := b.steps + x.pool.spent} codes x
            (supply Raw.Full.unit out.value out.choices)
          y.pool = Typed.joined {x.pool with spent := out.state.ticks + x.pool.spent} parent out.value ∧
          y.stack x.pool.current.id = none ∧ y.stack parent.id = x.stack parent.id := by
  have h := checked ok
  obtain ⟨bound,answer,post,wide⟩ := joinedContract valid h.index h.body h.child.good pre total oracle
  refine ⟨bound,answer,post,?_⟩
  intro budget fuel depth steps enough
  obtain ⟨done,wake⟩ := wide budget fuel depth steps enough
  exact ⟨done,accounted h done,wake⟩

#print axioms accounted
#print axioms joined
end Makoto.S1.Cooperative.Network.Typed.Spawn
