import HostCellStep

/-! The wrapper consumes the raw handle exactly once. A denied request
    is distinct from a malformed call, and still advances the cursor. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep
open Schema Raw.Full SharedCells
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {obs : Machine.Obs} {q u : Node obs}
  {o : Heap.Oracle} {ctrl : Raw.Config Raw.Window} {site dst callee src : Nat} {h : Handle}
  {op : EchoShared.Op} {a : Raw.Advice}

theorem stepped (ok : advance p b q op a = some ctrl) :
    EchoShared.declarations p = true ∧ Calls.shape p q.data.host.calls = true ∧
    (∃ w k stmt next, q.ctrl.live.stack = .block w :: k ∧
      Raw.machine.fetch w = some (stmt,next) ∧ EchoShared.instruction stmt = some op) ∧
    spent Raw.machine b q.ctrl = false ∧
    (Raw.step Raw.machine p b a q.ctrl).status = .running ∧
    ctrl = (Raw.step Raw.machine p b a q.ctrl).state := by
  simp only [advance,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨_,_,_,⟨_,declarations⟩,_,⟨_,shape⟩,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i w tail stack
  simp only [Prod.exists,Calls.guarded,Option.pure_def,Option.some.injEq,
    Option.bind_eq_some_iff,Bool.not_eq_true'] at ok
  obtain ⟨stmt,next,here,_,⟨read,room⟩,_,running,rfl⟩ := ok
  exact ⟨declarations,shape,⟨w,tail,stmt,next,stack,here,read⟩,room,running,rfl⟩

theorem publishOk (step : advance p b q (.take site dst callee src) = some ctrl)
    (empty : hole q dst = true) (has : q.aux src = some (raw h))
    (vacant : (store q).locals[src]? = some Raw.Full.empty)
    (typed : kind site dst callee src h (raw h) = true) (o : Heap.Oracle) :
    publish p b o q site dst callee src h = some (published o q ctrl dst src h) := by
  have take : Makoto.S1.operand q.aux (.move src) = some (raw h,setSlot q.aux src none) := by
    rw [Makoto.S1.operand,readSlot,has]
    cases h with | mk _ k _ => cases k <;> rfl
  cases bit : o q.data.next <;>
    simp [publish,step,empty,vacant,take,typed,Heap.run,bit,guard,published,wrapped]

theorem publishedSeparate (overlap : Separate q) (empty : hole q dst = true) :
    Separate (published o q ctrl dst src h) := by
  simp only [hole,Bool.and_eq_true,beq_iff_eq] at empty
  intro i atSlot
  change (store q).locals[i]? = _
  by_cases here : i = dst
  · subst i; exact empty.1
  by_cases old : i = src
  · subst i; simp [published,setSlot,here] at atSlot
  apply overlap
  simpa only [published,setSlot,if_neg here,if_neg old] using atSlot

theorem publishedSlots (ne : src ≠ dst) :
    let t := published o q ctrl dst src h
    t.aux src = none ∧
    t.aux dst = some (.optional (if o q.data.next then some (wrapped h) else none)) ∧
    t.data.next = q.data.next + 1 ∧ t.data.host = q.data.host ∧ t.data.stock = q.data.stock ∧
    ∀ i, i ≠ src → i ≠ dst → t.aux i = q.aux i := by
  refine ⟨?_,?_,rfl,rfl,rfl,fun i x y => ?_⟩ <;> simp_all [published,setSlot]

theorem publishExact (ok : publish p b o q site dst callee src h = some u) :
    ∃ next, advance p b q (.take site dst callee src) = some next ∧
      hole q dst = true ∧ q.aux src = some (raw h) ∧
      (store q).locals[src]? = some Raw.Full.empty ∧ kind site dst callee src h (raw h) = true ∧
      u = published o q next dst src h := by
  have saved := ok
  simp only [publish,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Prod.exists,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨next,ctrl,_,⟨dest,clear⟩,v,t,move,_,typed,_⟩ := ok
  have eq : v = raw h := by
    unfold kind at typed
    split at typed <;> try contradiction
    all_goals
      rename_i i k _
      simp only [decide_eq_true_eq] at typed
      simp [raw,k]
      first | exact typed.2.2.2.2.1 | exact typed.2.2.2.2.2.1
  subst v
  have has : q.aux src = some (raw h) := by
    simp only [Makoto.S1.operand,readSlot,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Calls.guarded,Option.pure_def,Option.some.injEq] at move
    obtain ⟨x,⟨z,read,_,_,rfl⟩,move⟩ := move
    split at move <;> try contradiction
    have eq : z = raw h := congrArg Prod.fst (Option.some.inj move)
    rw [eq] at read
    exact read
  exact ⟨next,ctrl,dest,has,clear,typed,Option.some.inj
    (saved.symm.trans (publishOk ctrl dest has clear typed o))⟩

end Makoto.S1.HostLive.StaticFlow.CellStep
