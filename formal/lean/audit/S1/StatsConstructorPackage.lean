import StatsConstructorStack
import DataPackageLaws

/-! A mixed proof table. Ordinary rows use the existing package replay
    with its checked call laws. A constructor row names all three sites
    and kinds in Core order and invokes the proved direct decision.
    There is no fallback from a failed certificate to a different rule. -/
namespace Makoto.S1.Raw.Full.Goal.Package.Composed
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4000000

abbrev Labels := List (Option Nat × StatsConstructor.Kind)
def labels (c : StatsConstructor.Plan) : Labels :=
  c.questions.map fun q => (q.goal.site,q.kind)

inductive Row (α : Type) where
  | ordinary (proofs : List α)
  | constructor (inventory : Labels)

variable {α : Type} (r : Replay α) (d : Defined.Derivation)

def function (p : Program) (f : Func) : Row α → Bool
  | .ordinary as => Defined.function r d p f as
  | .constructor keys =>
    match StatsConstructor.plan p f with
    | none => false
    | some c => decide (keys = labels c) && StatsConstructor.verdict p f == some true

def table (p : Program) (rows : List (Row α)) : Bool :=
  decide (rows.length = p.fns.length) && p.fns.zipIdx.all fun (f,i) =>
    (rows[i]?).any (function r d p f)

def verifyAt (level : Nat → Nat) (fuel : Nat) (bytes : List UInt8) (rows : List (Row α)) :
    Option Program := do
  let p ← decodeAt fuel bytes
  guard (Laws.modeled p level && Calls.accepts handed p && layered p && table r d p rows)
  return p

variable {r d} {level : Nat → Nat} {p : Program} {f : Func} {i fuel : Nat}
variable {bytes : List UInt8} {rows : List (Row α)} {keys : Labels}

theorem ordinaryTable (rows : List (List α)) :
    table r d p (rows.map Row.ordinary) = Defined.table r d p rows := by
  simp only [table,Defined.table,List.length_map,List.getElem?_map,Option.any_map]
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

theorem constructorProof [Meaning] (good : function r d p f (.constructor keys) = true) :
    ∃ c, StatsConstructor.plan p f = some c ∧ keys = labels c ∧
      StatsConstructor.AllValid p c.questions := by
  simp only [function] at good
  split at good <;> try contradiction
  rename_i c read
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at good
  exact ⟨c,read,good.1,(StatsConstructor.verdict_iff (by simp [StatsConstructor.goals,read])).mp good.2⟩

theorem covered [m : Meaning] (eqs : Follows p m) (ok : table r d p rows = true) : Covered p := by
  intro i f index body
  obtain ⟨entry,_,good⟩ := atFunction ok index
  cases entry with
  | ordinary proofs =>
    obtain ⟨gs,made,valid⟩ := Defined.generated (r := r) (d := d) (as := proofs) eqs body good
    exact ordinary made valid
  | constructor keys =>
    obtain ⟨_,read,_,valid⟩ := constructorProof good
    exact constructorRule read valid

/-- A constructor row also guarantees the stronger independently
    interpreted result clauses at every successful external return. -/
def Exact (p : Program) (rows : List (Row α)) : Prop :=
  ∀ (i : Nat) f keys, p.fns[i]? = some f → rows[i]? = some (.constructor keys) →
    ∃ c, StatsConstructor.plan p f = some c ∧ keys = labels c ∧
      ∀ args b n input out, Calls.enter p i args b n input = .success out →
        args = [] ∧ out.value = c.result ∧ StatsRefinement.Valid p c.refined out.value ∧
        ∀ a ∈ f.ensures, StatsConstructor.satisfied out.value a = some true

theorem exactReturns [m : Meaning] (eqs : Follows p m) (accepted : Calls.accepts handed p = true)
    (ok : table r d p rows = true) : Exact p rows := by
  intro i f keys index key
  obtain ⟨entry,found,good⟩ := atFunction ok index
  rw [key] at found
  cases found
  obtain ⟨c,read,same,valid⟩ := constructorProof good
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
  have holds := safe (b := b) (n := n) accepted (covered eqs ok) index body admissible pre input
  rw [ran] at holds
  have typed := Static.fitsHas fits'
  exact ⟨rfl,(StatsConstructor.resultPromise read valid typed).mp holds,
    StatsConstructor.exactPromise read valid typed holds⟩

theorem correct (ok : verifyAt r d level fuel bytes rows = some p) :
    (∀ q, Represents bytes q ↔ q = p) ∧ Exact p rows ∧
    (∃ m, Follows p m) ∧ ∀ m, Follows p m → @Package.Correct m p := by
  simp only [verifyAt,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨q,read,_,passed,rfl⟩ := ok
  simp [guard] at passed
  obtain ⟨ground,accepted,levels,verified⟩ := passed
  obtain ⟨m,eqs⟩ := Laws.existsMeaning ground
  exact ⟨uniqueAt read,exactReturns eqs accepted verified,⟨m,eqs⟩,
    fun _ follows => package accepted levels (covered follows verified)⟩

end Makoto.S1.Raw.Full.Goal.Package.Composed
