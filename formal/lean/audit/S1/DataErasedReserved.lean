import DataErasedReceipts

/-! The frame checker has an empty sequence slot for a ghost, but
    no scalar ghost slots. Use the corresponding reserved layout and
    compare every regenerated obligation with the original declaration
    table before accepting any proof. Instructions remain unmodified. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Reserved
open Schema Binding
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 8192

private def equalRow (a b : Obligation) : Decidable (a = b) := by
  cases a
  cases b
  rw [Obligation.mk.injEq]
  infer_instance

def slotsOK (f : Func) : Bool :=
  f.locals.zipIdx.all fun (d,i) => !d.ghost || (decide (f.params.length ≤ i) && Binding.plain d)

def source (p : Program) (fuel : Nat) : Option Rows :=
  p.fns.zipIdx.mapM fun (f,i) => do
    if f.body.isSome then return (i,← Erased.goals p f fuel)
    else return (i,[])

local instance : DecidableEq Obligation := equalRow

def assemble (bs : List UInt8) (level : Nat → Nat) (fuel : Nat) : Option (Program × Rows) := do
  let p ← Erased.read bs
  guard (p.fns.all slotsOK)
  let rows ← source p fuel
  let q := runtime p
  let actual ← inspect (Calls.sureWith true) q level fuel
  guard (rows = actual)
  guard (wide p = wide q ∧ wide q = wide (table q))
  return (p,rows)

def verify (bs base : Cert.Bytes) (level : Nat → Nat) (fuel : Nat)
    (proofs : List (List Receipts.File)) : Option (Program × Rows) := do
  let (p,rows) ← assemble bs level fuel
  guard (Receipts.complete base p proofs rows)
  return (p,rows)

variable {p : Program} {bs base : Cert.Bytes} {rows : Rows} {level : Nat → Nat} {fuel i : Nat}
    {f : Func} {proofs : List (List Receipts.File)} {args : List Value}

theorem original {code : Block} (ok : source p fuel = some rows)
    (index : p.fns[i]? = some f) (body : f.body = some code) :
    ∃ gs, (i,gs) ∈ rows ∧ Erased.goals p f fuel = some gs := by
  unfold source at ok
  obtain ⟨_,mem,out⟩ := atMember ok (f,i) (List.mem_zipIdx_iff_getElem?.mpr index)
  simp only [body,Option.isSome_some,if_true,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at out
  obtain ⟨gs,done,rfl⟩ := out
  exact ⟨gs,mem,done⟩

theorem prepared (ok : assemble bs level fuel = some (p,rows)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ p.fns.all slotsOK = true ∧
    source p fuel = some rows ∧ inspect (Calls.sureWith true) (runtime p) level fuel = some rows ∧
    Compatible p (runtime p) ∧ wide (runtime p) = wide (table (runtime p)) := by
  simp only [assemble,exactRead,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,read,_,slots,_,raw,_,checked,_,same,_,⟨width,version⟩,rfl,rfl⟩ := ok
  exact ⟨Raw.uniqueAt read,slots,raw,by rw [same,checked],⟨rfl,width⟩,version⟩

theorem declared {j : Nat} {d : LocalDecl} (ok : slotsOK f = true) (hit : f.locals[j]? = some d)
    (ghost : d.ghost = true) :
    f.params.length ≤ j ∧ logical (reserve d) = d.ty ∧ ghostSlot (reserve d) = true := by
  have h := List.all_eq_true.mp ok (d,j) (List.mk_mem_zipIdx_iff_getElem?.mpr hit)
  simp only [ghost,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1,roundtrip ghost h.2⟩

theorem param {j : Nat} {d : LocalDecl} (ok : slotsOK f = true) (index : j < f.params.length)
    (hit : (Binding.shape f).locals[j]? = some d) : f.locals[j]? = some d := by
  simp only [Binding.shape,List.getElem?_map] at hit
  obtain ⟨x,found,rfl⟩ := Option.map_eq_some_iff.mp hit
  have no : x.ghost = false := Bool.eq_false_iff.mpr fun h =>
    Nat.not_le.mpr index (declared ok found h).1
  simpa [reserve,no] using found

theorem fitsAt (p : Program) : fits (runtime p) = fits p := by
  funext holes n
  induction n with
  | zero => funext ty v; rw [fits,fits]
  | succ n ih =>
    funext ty v
    unfold fits
    split <;> try rfl
    all_goals
      rename_i eq
      first | cases eq | rename_i h; cases h
      simp only [ih] <;> rfl

theorem admissible (ok : slotsOK f = true) (good : Static.Admissible p f args) :
    Static.Admissible (runtime p) (Binding.shape f) args := by
  refine ⟨good.count,fun j v d arg hit => ?_,good.live,good.distinct⟩
  rw [fitsAt]
  have inside := (List.getElem?_eq_some_iff.mp arg).choose
  rw [good.count] at inside
  exact good.typed j v d arg (param ok inside hit)

variable [Meaning]

theorem precondition (ok : slotsOK f = true) (h : Compatible p (runtime p))
    (good : Static.Admissible p f args) (pre : Requires p f args) :
    Requires (runtime p) (Binding.shape f) args := by
  refine ⟨fun j v d ty arg hit kind => ?_,?_⟩
  · have inside := (List.getElem?_eq_some_iff.mp arg).choose
    rw [good.count] at inside
    rw [← h.limit]
    exact pre.1 j v d ty arg (param ok inside hit) kind
  exact ((h.pre f args).mp pre).2

theorem verified (ok : verify bs base level fuel proofs = some (p,rows)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ source p fuel = some rows ∧ All p rows ∧
    Receipts.complete base p proofs rows = true ∧ Package.Correct (runtime p) := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨⟨_,_⟩,made,_,all,rfl,rfl⟩ := ok
  obtain ⟨unique,_,raw,checked,_,version⟩ := prepared made
  have replay := Receipts.covered all
  exact ⟨unique,raw,Evidence.valid replay,all,
    packageCorrect (Calls.sureWithLend true) checked version (Evidence.valid replay)⟩

/-- The preconditions and postconditions here use the unmodified source
    declaration table. Only the runtime invocation uses reserved slots. -/
def Runs (p : Program) (f : Func) (i : Nat) (code : Block) (args : List Value)
    (input : Calls.Oracle) : Prop :=
    (∀ b n, (∃ out, Calls.enter (runtime p) i args b n input = .success out ∧
        Promises p f args out.memory.live.store out.value ∧ Calls.Ensures (runtime p) i args b n out input) ∨
      ∃ site tick, Calls.enter (runtime p) i args b n input = .rejected .limit site tick) ∧
    (f.mayDiverge = false → ∃ depth steps, ∀ b : Budget, depth ≤ b.depth → steps ≤ b.steps →
      ∀ n, rank b (⟨Raw.start machine i code,[],0⟩ : Config Window) < n →
        ∃ out, Calls.enter (runtime p) i args b n input = .success out ∧
          Promises p f args out.memory.live.store out.value ∧ Calls.Ensures (runtime p) i args b n out input)

theorem transfer (made : assemble bs level fuel = some (p,rows))
    (correct : Package.Correct (runtime p))
    {code : Block} (idx : p.fns[i]? = some f) (body : f.body = some code)
    (good : Static.Admissible p f args) (pre : Requires p f args)
    (input : Calls.Oracle) :
    Runs p f i code args input := by
  obtain ⟨_,all,_,_,h,_⟩ := prepared made
  have localOK := List.all_eq_true.mp all f (List.mem_of_getElem? idx)
  have find : (runtime p).fns[i]? = some (Binding.shape f) := by simp [runtime,idx]
  obtain ⟨safe,total⟩ := correct i (Binding.shape f) code args input find body (admissible localOK good)
    (precondition localOK h good pre)
  constructor
  · intro b n
    rcases safe b n with ⟨out,done,post,right⟩ | exhausted
    · exact .inl ⟨out,done,(h.post f args _ _).mpr post,right⟩
    · exact .inr exhausted
  · intro finite
    obtain ⟨depth,steps,run⟩ := total finite
    refine ⟨depth,steps,fun b room time n rank' => ?_⟩
    obtain ⟨out,done,post,right⟩ := run b room time n rank'
    exact ⟨out,done,(h.post f args _ _).mpr post,right⟩

theorem executes (ok : verify bs base level fuel proofs = some (p,rows))
    {code : Block} (idx : p.fns[i]? = some f) (body : f.body = some code)
    (good : Static.Admissible p f args) (pre : Requires p f args)
    (input : Calls.Oracle) :
    Runs p f i code args input := by
  obtain ⟨_,_,_,_,correct⟩ := verified ok
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨⟨program,qs⟩,made,_,_,rfl,rfl⟩ := ok
  exact transfer made correct idx body good pre input

#print axioms transfer
#print axioms executes
#print axioms original
#print axioms prepared
#print axioms declared
#print axioms param
#print axioms fitsAt
#print axioms admissible
#print axioms precondition
#print axioms verified
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Reserved
