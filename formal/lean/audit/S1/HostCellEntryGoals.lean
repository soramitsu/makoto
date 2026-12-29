import HostCellEntrySource

/-! Entry obligations separate the end of ordinary evaluation from
    the local task obligations. A task result has no store, so its
    predicate must imply the original postcondition at every store. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {obs : HostLive.Machine.Obs} {b : Raw.Budget}
    {a : HostBox.Request obs} {o : Heap.Oracle} {q : Node obs} {n k : Nat}
    {c : Raw.Config Raw.Window} {s : HostBox.Memory obs} {bs : List UInt8} {t : Store}

open Tasks.Rights (SafeProgress)

abbrev PoolState (obs : Machine.Obs) := Tasks.State (Node obs) Raw.Full.Value Raw.Full.Fault

variable {inv : Contract obs} {rest : Driver obs} {tags : WorkerTags}

structure AllGoals [Meaning] (p : Schema.Program) (a : HostBox.Request obs)
    (inv : Contract obs) (rest : Driver obs) (tags : WorkerTags) : Prop where
  entry : ∃ f, p.fns[a.fid]? = some f ∧ Static.Admissible p f a.args ∧ Requires p f a.args ∧
    ∀ v, inv.result a.fid v → ∀ t, Promises p f a.args t v
  first : ∃ q, enter p a = some q ∧ inv.frame a.fid q
  localSteps : Constructor.AllGoals inv p a.budget rest
  rights : Others inv p a.budget rest tags

def Scheduled [Meaning] (p : Schema.Program) (a : HostBox.Request obs)
    (inv : Contract obs) (rest : Driver obs) (tags : WorkerTags) (f : Func) (q : Node obs) :=
  let m := machine p a.budget a.oracle rest
  let rules := spec inv p a.budget
  ∀ out : PoolState obs, Tasks.Reachable m (Tasks.initial a.fid q) out →
    out.valid rules a.fid ∧ SafeProgress (permits p tags) m rules a.fid out ∧
    (∀ why, out ≠ .fault why) ∧
    (∀ v, out = .exit v → ∀ t, Promises p f a.args t v)

structure Correct [Meaning] (p : Schema.Program) (a : HostBox.Request obs)
    (inv : Contract obs) (rest : Driver obs) (tags : WorkerTags) : Prop where
  reaches : ∃ f c t q, Opening p a q f c t
  every : ∀ f c t q, Opening p a q f c t →
    Static.Admissible p f a.args ∧ Requires p f a.args ∧
    BoxOracle.Flow a.oracle (HostBox.box (HostBox.start a f t)) (HostBox.box q.data) ∧
    0 < q.data.stock.length ∧ Scheduled p a inv rest tags f q

variable [Meaning]

theorem correct (decoded : Raw.decodeAll bs = some p) (ok : AllGoals p a inv rest tags) :
    (∀ z, Raw.Represents bs z ↔ z = p) ∧ Correct p a inv rest tags := by
  obtain ⟨⟨f,idx,args,pre,post⟩,⟨q,hit,frame⟩,rules,others⟩ := ok
  obtain ⟨unique,work⟩ := safe decoded rules others
  obtain ⟨g,c,t,entered⟩ := open_iff.mp hit
  refine ⟨unique,⟨g,c,t,q,entered⟩,?_⟩
  intro g y u r h
  cases Option.some.inj (idx.symm.trans h.function)
  cases Option.some.inj (hit.symm.trans (open_iff.mpr ⟨_,_,_,h⟩))
  obtain ⟨flow,stock,_⟩ := h.issued
  refine ⟨args,pre,flow,stock,?_⟩
  have blank := h.arrived.1.blank
  have apart : Separate q := by intro i value; rw [blank] at value; contradiction
  intro out path
  obtain ⟨valid,responsive⟩ := work a.fid q apart frame blank a.oracle out path
  refine ⟨valid,responsive,?_,?_⟩
  · rintro _ rfl
    exact valid
  · rintro v rfl
    exact post v valid

#print axioms correct

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
