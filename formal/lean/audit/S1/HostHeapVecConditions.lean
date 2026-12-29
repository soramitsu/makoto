import HostHeapVecExternal
import HostHeapSmaller
import HostHeapContracts

/-! The reserve-and-return helper has a precise postcondition over
    the original vector and the fresh stock issued by the entry rule.
    The postcondition does not observe the unspent stock. -/
namespace Makoto.S1.HostReserve.StaticVec
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {obs : Obs} {p : Schema.Program} {f : Func} {s : Store}
  {a : VC.Input} {limit : Bool} {post : VC.Contract}

/-- The returned bit, elements, capacity, backing name and retired names
    agree with one of the two allocation answers to this request. -/
def outcome (a : VC.Input) : VC.Contract := fun p f c z v =>
  c.ticks = 2 ∧ z.world = a.world ∧ z.calls.live.store.every label = true ∧
  ∃ l i j o first last sp ep s q yes,
    let code : Block := [⟨kind l i j o,first,sp⟩,⟨ret l,last,ep⟩]
    let m := Calls.boot f a.fid s a.budget a.input
    let id := VC.Bound.base a f s
    let d := choose q yes
    beginAt machine p a.fid = some ⟨Raw.start machine a.fid code,[],0⟩ ∧
    arguments p f a.args = some s ∧
    HostReserve.prepare p m (kind l i j o) = some q ∧
    v = Full.bit d.ok ∧ z.calls = Machine.put m (HostReserve.write s q d id) ∧
    z.calls.live.store.locals[j]? = some (q.value (name q d id) d.cap) ∧
    Heap.Post q.request (reply q d) ∧ z.next = a.next + Heap.draws q.request

/-- Use the actual initial stock of the VC, including its choice of
    fresh name above every visible name in the supplied arguments. -/
theorem generate {fuel : Nat} (index : p.fns[a.fid]? = some f) (ok : accepts p f = true)
    (input : arguments p f a.args = some s) (depth : 0 < a.budget.depth)
    (time : 2 ≤ a.budget.steps) (enough : 2 ≤ fuel)
    (usePost : ∀ c z v, outcome a p f c z v → post p f c z v) :
    VC.conditions p (VC.Bound.atFuel a fuel) obs limit
      (VC.Bound.visiblePost post) := by
  obtain ⟨n,rfl⟩ : ∃ n, fuel = n+2 := ⟨fuel-2,by omega⟩
  obtain ⟨_,l,i,j,o,first,last,sp,ep,_,_,body,_⟩ := accepted ok
  let code : Block := [⟨kind l i j o,first,sp⟩,⟨ret l,last,ep⟩]
  let c : Config Window := ⟨Raw.start machine a.fid code,[],0⟩
  have initial : beginAt machine p a.fid = some c := by simp [beginAt,index,body,c,code]
  obtain ⟨prep,_⟩ := unpack input
  refine ⟨depth,f,c,s,index,initial,prep,VC.every.mpr (fun oracle tape => ?_)⟩
  let id := VC.Bound.base a f s
  let ids := List.range' (id+1) (n+1)
  let v := boot f a.fid s a.budget a.input a.world tape a.next (id::ids)
  change VC.accept limit (VC.Bound.visiblePost post p f)
    (drive machine (HostReserve.engine obs oracle) p f a.budget (n+2) c v)
  obtain ⟨code',l',i',j',o',first',last',sp',ep',q,rfl,start,site,ran,names,vec,_,heap,draws,_⟩ :=
    external index ok input depth time a.input a.world tape a.next id ids oracle n
  have same := Option.some.inj (initial.symm.trans start)
  rw [same,ran]
  apply usePost
  exact ⟨rfl,rfl,names,l',i',j',o',first',last',sp',ep',s,q,oracle a.next,
    start,input,site,rfl,rfl,vec,heap,draws⟩

/-- Two units of fuel suffice even when the overall budget is large. -/
theorem returns (index : p.fns[a.fid]? = some f) (ok : accepts p f = true)
    (input : arguments p f a.args = some s) (depth : 0 < a.budget.depth)
    (time : 2 ≤ a.budget.steps) (enough : 2 ≤ a.fuel) :
    VC.satisfies p a obs false (outcome a) :=
  VC.functionIff.mp (generate (a := a) (post := outcome a) index ok input depth time enough
    (fun _ _ _ h => h))

/-- For every positive depth, safety at every step and fuel budget,
    plus a required return once two steps and the cutoff fuel fit. -/
theorem verified (index : p.fns[a.fid]? = some f) (ok : accepts p f = true)
    (input : arguments p f a.args = some s) (depth : 0 < a.budget.depth)
    (time : limit = false → 2 ≤ a.budget.steps)
    (usePost : ∀ c z v, outcome a p f c z v → post p f c z v) :
    VC.Bound.verified p a obs limit post := by
  cases limit with
  | true =>
    apply VC.Bound.cover 2
    intro m enough
    exact generate (a := VC.Bound.atSteps a m) index ok input depth enough
      (by unfold VC.Bound.threshold; omega) usePost
  | false =>
    exact VC.Bound.exactCheck.mp (generate index ok input depth (time rfl)
      (by unfold VC.Bound.threshold; omega) usePost)

theorem precise (index : p.fns[a.fid]? = some f) (ok : accepts p f = true)
    (input : arguments p f a.args = some s) (depth : 0 < a.budget.depth)
    (time : limit = false → 2 ≤ a.budget.steps) :
    VC.Bound.verified p a obs limit (outcome a) :=
  verified index ok input depth time (fun _ _ _ h => h)

theorem original [Raw.Full.Goal.Meaning] (index : p.fns[a.fid]? = some f)
    (ok : accepts p f = true) (input : arguments p f a.args = some s)
    (clauses : f.ensures = []) (depth : 0 < a.budget.depth)
    (time : limit = false → 2 ≤ a.budget.steps) :
    VC.Bound.verified p a obs limit (VC.Package.promises a.args) := by
  apply verified index ok input depth time
  intro _ _ _ _ c member
  simp [clauses] at member

/-- The fixture has an empty source postcondition. Also check the
    operator and the actual return operand before certifying the slot. -/
def entryCheck (p : Schema.Program) (fid : Nat) : Bool :=
  p.fns[fid]?.any fun f => accepts p f && f.ensures.isEmpty

theorem fromBytes [Raw.Full.Goal.Meaning] {bytes : List UInt8} {fid : Nat}
    (read : Raw.decodeAll bytes = some p) (checked : entryCheck p fid = true) :
    (∀ q, Raw.Represents bytes q ↔ q = p) ∧
    ∃ f, p.fns[fid]? = some f ∧
      ∀ a : VC.Input, a.fid = fid → (arguments p f a.args).isSome = true →
      0 < a.budget.depth → ∀ obs limit, (limit = false → 2 ≤ a.budget.steps) →
        VC.Bound.verified p a obs limit (outcome a) ∧
        VC.Bound.verified p a obs limit (VC.Package.promises a.args) := by
  simp only [entryCheck,Option.any_eq_true,Bool.and_eq_true,List.isEmpty_iff] at checked
  obtain ⟨f,index,ok,clauses⟩ := checked
  refine ⟨Raw.uniqueAt read,f,index,?_⟩
  intro a atSlot accepted depth obs limit time
  obtain ⟨s,prep⟩ := Option.isSome_iff_exists.mp accepted
  have found : p.fns[a.fid]? = some f := atSlot.symm ▸ index
  exact ⟨precise found ok prep depth time,original found ok prep clauses depth time⟩

#print axioms fromBytes
end Makoto.S1.HostReserve.StaticVec
