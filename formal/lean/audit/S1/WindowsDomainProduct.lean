import WindowsDomainValues

/-! Preflight the complete product cardinality before allocating any
    argument list. The first parameter varies slowest. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Domain
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

abbrev Tuple := List Raw.Full.Value

def size (limit : Nat) : List LocalDecl → Option Nat
  | [] => if 1 ≤ limit then some 1 else none
  | d::ds => do
    let n ← cardinal d.ty
    let m ← size limit ds
    guard (n * m ≤ limit)
    return n * m

def tuples : List LocalDecl → List Tuple
  | [] => [[]]
  | d::ds =>
    let rest := tuples ds
    (values d.ty).flatMap fun v => rest.map (v :: ·)

variable {ds : List LocalDecl} {d : LocalDecl} {limit total : Nat}

theorem productSize (ok : size limit (d::ds) = some total) :
    ∃ n m, cardinal d.ty = some n ∧ size limit ds = some m ∧
      total = n*m ∧ total ≤ limit := by
  simp only [size,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨n,head,m,tail,_,room,rfl⟩ := ok
  exact ⟨n,m,head,tail,rfl,room⟩

theorem columnLength (head : List Raw.Full.Value) (rest : List Tuple) :
    (head.flatMap fun v => rest.map (v :: ·)).length = head.length * rest.length := by
  induction head with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons,ih,Nat.succ_mul,Nat.add_comm]

theorem measured (ok : size limit ds = some total) :
    (tuples ds).length = total ∧ 0 < total ∧ total ≤ limit := by
  induction ds generalizing total with
  | nil =>
    simp only [size] at ok
    split at ok
    · cases ok
      exact ⟨rfl,Nat.zero_lt_succ _,by assumption⟩
    · contradiction
  | cons d ds ih =>
    obtain ⟨n,m,head,tail,rfl,le⟩ := productSize ok
    obtain ⟨len,positive,_⟩ := ih tail
    obtain ⟨count,pos⟩ := cardinalExact head
    exact ⟨by simp only [tuples,columnLength,count,len],Nat.mul_pos pos positive,le⟩

theorem uniqueTuples (ds : List LocalDecl) : (tuples ds).Nodup := by
  induction ds with
  | nil => simp [tuples]
  | cons d ds ih =>
    unfold List.Nodup at ih ⊢
    rw [tuples]
    apply List.pairwise_flatMap.mpr
    constructor
    · intro v _
      apply List.pairwise_map.mpr
      exact ih.imp fun {_ _} ne eq => ne (List.cons.inj eq).2
    · apply (distinctValues d.ty).imp
      intro a b ne x hx y hy eq
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
      exact ne (List.cons.inj eq).1

theorem member {xs : Tuple} :
    xs ∈ tuples (d::ds) ↔ ∃ v ∈ values d.ty, ∃ rest ∈ tuples ds, xs = v :: rest := by
  simp only [tuples,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨v,h,rest,t,rfl⟩
    exact ⟨v,h,rest,t,rfl⟩
  rintro ⟨v,h,rest,t,rfl⟩
  exact ⟨v,h,rest,t,rfl⟩

#print axioms productSize
#print axioms columnLength
#print axioms measured
#print axioms uniqueTuples
#print axioms member
end Makoto.S1.Cooperative.Network.Typed.Fork.Domain
