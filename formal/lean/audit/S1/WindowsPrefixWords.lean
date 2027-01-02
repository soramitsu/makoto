import WindowsDomainCertificate

/-! A byte call can also report EOF. The input oracle permits a byte
    after EOF, so a complete input table branches 257 ways at every
    index. Check the cap by division before constructing a table. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Prefix
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

abbrev Word := List (Option UInt8)

def symbols : List (Option UInt8) :=
  none :: List.ofFn fun i : Fin 256 => some (UInt8.ofFin i)

def words : Nat → List Word
  | 0 => [[]]
  | n+1 =>
    let tail := words n
    symbols.flatMap fun v => tail.map (v :: ·)

def room : Nat → Nat → Bool
  | 0, cap => decide (1 ≤ cap)
  | n+1, cap => if cap < 257 then false else room n (cap / 257)

theorem capacity (n cap : Nat) : room n cap = true ↔ 257^n ≤ cap := by
  induction n generalizing cap with
  | zero => simp [room]
  | succ n ih =>
    rw [room,Nat.pow_succ]
    split
    · have one : 0 < 257^n := Nat.pow_pos (by decide)
      simp only [Bool.false_eq_true, false_iff]; omega
    · rw [ih,Nat.le_div_iff_mul_le (by decide)]

theorem alphabet (x : Option UInt8) : x ∈ symbols := by
  cases x with
  | none => exact List.mem_cons_self
  | some v => exact List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨v.toFin,rfl⟩)

theorem symbolOrder : symbols.Nodup := by
  rw [symbols,List.nodup_cons]
  refine ⟨by simp,?_⟩
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [List.getElem_ofFn,Option.some.injEq] at eq
  exact Nat.ne_of_lt lt (congrArg UInt8.toNat eq)

theorem distinct (n : Nat) : (words n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    unfold List.Nodup at ih ⊢
    rw [words]
    apply List.pairwise_flatMap.mpr
    constructor
    · intro v _
      apply List.pairwise_map.mpr
      exact ih.imp fun {_ _} ne eq => ne (List.cons.inj eq).2
    · apply symbolOrder.imp
      intro a b ne x hx y hy eq
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
      exact ne (List.cons.inj eq).1

theorem countWords (n : Nat) : (words n).length = 257^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have step (vs : List (Option UInt8)) :
        (vs.flatMap fun v => (words n).map (v :: ·)).length = vs.length * 257^n := by
      induction vs with
      | nil => simp
      | cons v vs more => simp [List.flatMap_cons,more,ih,Nat.succ_mul,Nat.add_comm]
    rw [words,step,Nat.pow_succ,Nat.mul_comm]
    simp [symbols]

theorem included (n : Nat) (xs : Word) : xs ∈ words n ↔ xs.length = n := by
  induction n generalizing xs with
  | zero => simp [words]
  | succ n ih =>
    simp only [words,List.mem_flatMap,List.mem_map]
    constructor
    · rintro ⟨_,_,ys,mem,rfl⟩
      exact congrArg Nat.succ ((ih ys).mp mem)
    cases xs with
    | nil => simp
    | cons x xs =>
      intro len
      exact ⟨x,alphabet x,xs,(ih xs).mpr (Nat.succ.inj len),rfl⟩

def oracle (xs : Word) : Calls.Oracle := fun j => xs[j]?.join

theorem represents (n : Nat) (i : Calls.Oracle) :
    ∃ xs ∈ words n, ∀ j, j < n → oracle xs j = i j := by
  refine ⟨List.ofFn (fun j : Fin n => i j.val),(included _ _).mpr (by simp),?_⟩
  intro j hj
  simp [oracle,hj]

#print axioms capacity
#print axioms alphabet
#print axioms symbolOrder
#print axioms distinct
#print axioms countWords
#print axioms included
#print axioms represents
end Makoto.S1.Cooperative.Network.Typed.Fork.Prefix
