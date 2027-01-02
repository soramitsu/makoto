import WindowsInvocationVerify

/-! Enumerate scalar arguments in machine word order. The range
    conversion is the same one used by the full interpreter. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Domain
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def cardinal : Schema.Ty → Option Nat
  | .Unit => some 1
  | .Bool => some 2
  | .Int t => some (2^Raw.Data.bits t)
  | _ => none

def integers (t : IntTy) (j : Fin (2^Raw.Data.bits t)) : Raw.Full.Value :=
  number (Raw.Full.value (Raw.Data.signed t) (BitVec.ofFin j)) t

def values : Schema.Ty → List Raw.Full.Value
  | .Unit => [unit]
  | .Bool => [bit false,bit true]
  | .Int t => List.ofFn (integers t)
  | _ => []

variable {p : Schema.Program} {ty : Schema.Ty} {v : Raw.Full.Value} {k : Nat}

theorem cardinalExact (ok : cardinal ty = some k) :
    (values ty).length = k ∧ 0 < k := by
  cases ty <;> simp [cardinal] at ok
  all_goals subst k; simp [values,Nat.pow_pos]

theorem integerExact {t : IntTy} :
    v ∈ values (.Int t) ↔ fits p false 64 (.Int t) v = true := by
  rw [values,List.mem_ofFn]
  constructor
  · rintro ⟨j,rfl⟩
    simp only [integers,number,fits,decide_true,Bool.true_and]
    exact (rangeEq ..).mpr (valueFits _)
  · intro ok
    cases Static.fitsHas ok <;> try contradiction
    rename_i n inside
    refine ⟨(BitVec.ofInt (Raw.Data.bits t) n).toFin,?_⟩
    unfold integers
    rw [BitVec.ofFin_toFin,Raw.Full.stored ((rangeEq ..).mp inside)]
    rfl

theorem scalarExact (ok : cardinal ty = some k) :
    v ∈ values ty ↔ fits p false 64 ty v = true := by
  cases ty <;> try contradiction
  case Unit =>
    constructor
    · intro mem
      cases List.mem_singleton.mp mem
      rfl
    · intro fit
      cases Static.fitsHas fit <;> first | contradiction | exact List.mem_cons_self
  case Bool =>
    constructor
    · intro mem
      rcases List.mem_cons.mp mem with rfl|rest
      · rfl
      cases List.mem_singleton.mp rest
      rfl
    · intro fit
      obtain ⟨b,rfl⟩ := Static.isBit (Static.fitsHas fit)
      cases b <;> simp [values]
  case Int => exact integerExact

theorem scalarFacts (mem : v ∈ values ty) :
    v.live = true ∧ v.owners = [] ∧ ∀ t, ty ≠ .Slice t := by
  cases ty <;> simp [values,List.mem_ofFn] at mem <;>
    try contradiction
  · subst v; simp [Value.every,filled,Value.owners,Kind.owns]
  · rcases mem with rfl|rfl <;> simp [bit,Value.every,filled,Value.owners,Kind.owns]
  · obtain ⟨j,rfl⟩ := mem
    simp [integers,number,Value.every,filled,Value.owners,Kind.owns]

theorem distinctValues (ty : Schema.Ty) : (values ty).Nodup := by
  cases ty <;> try exact List.nodup_nil
  case Unit => simp [values]
  case Bool => simp [values,bit]
  case Int t =>
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt eq
    simp only [values,List.getElem_ofFn,integers,number,Value.node.injEq,
      Kind.number.injEq,and_true] at eq
    have same := congrArg (BitVec.ofInt (Raw.Data.bits t)) eq
    rw [reread,reread] at same
    exact (Nat.ne_of_lt lt) (congrArg BitVec.toNat same)

#print axioms cardinalExact
#print axioms integerExact
#print axioms scalarExact
#print axioms scalarFacts
#print axioms distinctValues
end Makoto.S1.Cooperative.Network.Typed.Fork.Domain
