import StatsConsumerGoal

/-! An additional checked row at the consumer, alongside the original
    constructor and ordinary rows. Call site, binding, projection, callee
    and complete constructor inventory are all checked on the decoded Core. -/
namespace Makoto.S1.Raw.Full.Goal.Package.Consumer
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000

inductive Row (α : Type) where
  | existing (entry : Composed.Row α)
  | consume (expected : Tag) (proofs : List α)

variable {α : Type} (r : Replay α) (d : Defined.Derivation)

def function (p : Program) (f : Func) : Row α → Bool
  | .existing entry => Composed.function r d p f entry
  | .consume expected proofs =>
    match generate p f with
    | none => false
    | some (actual,gs) =>
      let (laws,regular) := gs.partition fun g => g.cls == .lemmaLaw
      decide (actual = expected) && laws.all (d.check p) && row r proofs regular

def table (p : Program) (rows : List (Row α)) : Bool :=
  decide (rows.length = p.fns.length) && p.fns.zipIdx.all fun (f,i) =>
    (rows[i]?).any (function r d p f)

def verifyAt (level : Nat → Nat) (fuel : Nat) (bytes : List UInt8) (rows : List (Row α)) :
    Option Program := do
  let p ← decodeAt fuel bytes
  guard (Laws.modeled p level && Calls.accepts handed p && layered p && table r d p rows)
  return p

variable {r d} {level : Nat → Nat} {p : Program} {f : Func} {i fuel : Nat} {tag' : Tag}
variable {bytes : List UInt8} {rows : List (Row α)} {proofs : List α}

theorem existingTable (rows : List (Composed.Row α)) :
    table r d p (rows.map Row.existing) = Composed.table r d p rows := by
  simp only [table,Composed.table,List.length_map,List.getElem?_map,Option.any_map]
  rfl

theorem atFunction (ok : table r d p rows = true) (index : p.fns[i]? = some f) :
    ∃ entry, rows[i]? = some entry ∧ function r d p f entry = true := by
  have mem := List.mk_mem_zipIdx_iff_getElem?.mpr index
  simp only [table,Bool.and_eq_true] at ok
  have yes := List.all_eq_true.mp ok.2 (f,i) mem
  change (rows[i]?).any (function r d p f) = true at yes
  cases found : rows[i]? with
  | none => simp [found] at yes
  | some entry => exact ⟨entry,rfl,by simpa [found] using yes⟩

theorem generated [m : Meaning] (eqs : Follows p m)
    (ok : function r d p f (.consume tag' proofs) = true) :
    ∃ gs, generate p f = some (tag',gs) ∧ ∀ g ∈ gs, g.Valid p := by
  simp only [function] at ok
  split at ok <;> try contradiction
  rename_i actual gs made
  simp only [List.partition_eq_filter_filter,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨rfl,laws⟩,receipts⟩ := ok
  refine ⟨gs,made,fun g mem => ?_⟩
  by_cases law : g.cls = .lemmaLaw
  · exact d.sound eqs (List.all_eq_true.mp laws g (List.mem_filter.mpr ⟨mem,by simp [law]⟩))
  · exact Package.valid receipts g (List.mem_filter.mpr ⟨mem,by simp [law]⟩)

theorem covered [m : Meaning] (eqs : Follows p m) (ok : table r d p rows = true) : Composed.Covered p := by
  intro i f index body Q
  obtain ⟨entry,_,good⟩ := atFunction ok index
  match entry with
  | .existing (.ordinary as) =>
    obtain ⟨gs,made,valid⟩ := Defined.generated (r := r) (d := d) (as := as) eqs body good
    exact Composed.ordinary made valid
  | .existing (.constructor keys) =>
    obtain ⟨_,read,_,valid⟩ := Composed.constructorProof (r := r) (d := d) (keys := keys) (p := p) (f := f) good
    exact Composed.constructorRule read valid
  | .consume _ _ =>
    obtain ⟨_,made,valid⟩ := generated eqs good
    exact sound made valid

/-- The stronger constructor guarantee is retained. This projection is
    used only to locate constructor labels in the Exact predicate. -/
def labelsOnly : Row α → Composed.Row α
  | .existing x => x
  | .consume .. => .ordinary []

theorem exactReturns [m : Meaning] (eqs : Follows p m) (accepted : Calls.accepts handed p = true)
    (ok : table r d p rows = true) : Composed.Exact p (rows.map labelsOnly) := by
  intro i f keys index key
  obtain ⟨entry,found,good⟩ := atFunction ok index
  rw [List.getElem?_map,found] at key
  have tagOK : entry = .existing (.constructor keys) := by
    match entry with
    | .existing x => change some x = some _ at key; rw [Option.some.inj key]
    | .consume .. => simp [labelsOnly] at key
  subst entry
  obtain ⟨c,read,same,valid⟩ := Composed.constructorProof (r := r) (d := d) (keys := keys) (p := p) (f := f) good
  refine ⟨c,read,same,?_⟩
  intro args b n input out ran
  have ck := StatsConstructor.checked read
  obtain ⟨g,_,_,_,start,_,_,_,_,_,fits',_⟩ := Calls.ensured ran
  obtain ⟨_,someG,_,_,initialized⟩ := start
  rw [index] at someG
  cases someG
  have count := (Calls.prepared initialized).2.1
  have emptyArgs : args = [] := by simpa [ck.params] using count
  subst args
  have admissible : Static.Admissible p f [] := ⟨count,by simp,by simp,by simp⟩
  have noPre : f.requires = [] := by
    unfold StatsConstructor.plan at read
    split at read <;> try contradiction
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at read
    obtain ⟨_,_,_,empty,_⟩ := read
    simp [guard] at empty
    exact empty.2.1
  have pre : Requires p f [] := ⟨by simp [Within],by simp [noPre]⟩
  obtain ⟨_,_,_,_,_,_,_,_,body⟩ := ck.body
  have holds := Composed.safe (b := b) (n := n) accepted (covered eqs ok) index body admissible pre input
  rw [ran] at holds
  have typed := Static.fitsHas fits'
  exact ⟨rfl,(StatsConstructor.resultPromise read valid typed).mp holds,
    StatsConstructor.exactPromise read valid typed holds⟩

theorem correct (ok : verifyAt r d level fuel bytes rows = some p) :
    (∀ q, Represents bytes q ↔ q = p) ∧ Composed.Exact p (rows.map labelsOnly) ∧
    (∃ m, Follows p m) ∧ ∀ m, Follows p m → @Package.Correct m p := by
  simp only [verifyAt,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨q,read,_,passed,rfl⟩ := ok
  simp [guard] at passed
  obtain ⟨ground,accepted,levels,verified⟩ := passed
  obtain ⟨m,eqs⟩ := Laws.existsMeaning ground
  exact ⟨uniqueAt read,exactReturns eqs accepted verified,⟨m,eqs⟩,
    fun _ follows => Composed.package accepted levels (covered follows verified)⟩

end Makoto.S1.Raw.Full.Goal.Package.Consumer
