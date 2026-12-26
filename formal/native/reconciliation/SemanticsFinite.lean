import SemanticsReached

/-! `SemanticsABI.Storage` asks a finite list of byte spans to read back every
mathematical input. The input contains an unbounded transaction depth. No
layout can satisfy that premise for an inhabited state type. -/
namespace NiuePay.SemanticsFinite
open SemanticsPending SemanticsABI SemanticsDecode
set_option autoImplicit false

/-- Every address inside a finite list of spans, with possible repeats. -/
def cells : List Span → List Nat
  | [] => []
  | p::ps => (List.range p.size).map (p.base + ·) ++ cells ps

theorem cells_mem {ps : List Span} {p : Span} (mem : p ∈ ps) {i : Nat}
    (hit : Contains p i) : i ∈ cells ps := by
  induction ps with
  | nil => simp at mem
  | cons q qs ih =>
    rcases List.mem_cons.mp mem with rfl | rest
    · refine List.mem_append.mpr (.inl (List.mem_map.mpr ⟨i-p.base,?_,?_⟩))
      · exact List.mem_range.mpr (by unfold Contains at hit; omega)
      · unfold Contains at hit; omega
    · exact List.mem_append.mpr (.inr (ih rest))

def code : Option UInt8 → Fin 257
  | none => 256
  | some b => ⟨b.toNat,by have := b.toNat_lt; omega⟩

theorem code_injective {a b : Option UInt8} (h : code a = code b) : a = b := by
  cases a <;> cases b <;> simp only [code,Fin.ext_iff] at h
  · rfl
  · rename_i b; have := b.toNat_lt; change 256 = b.toNat at h; omega
  · rename_i b; have := b.toNat_lt; change b.toNat = 256 at h; omega
  · exact congrArg some (UInt8.toNat_inj.mp h)

/-- The bytes on the finite footprint as one bounded numeral. -/
def number (h : Heap) : List Nat → Nat
  | [] => 0
  | i::is => (code (h i)).val + 257 * number h is

theorem number_lt (h : Heap) (is : List Nat) : number h is < 257 ^ is.length := by
  induction is with
  | nil => simp [number]
  | cons i is ih =>
    have := (code (h i)).isLt
    simp only [number,List.length_cons,Nat.pow_succ]
    omega

theorem number_injective {h k : Heap} {is : List Nat} (eq : number h is = number k is) :
    ∀ i ∈ is, h i = k i := by
  induction is with
  | nil => simp
  | cons i is ih =>
    simp only [number] at eq
    have a := (code (h i)).isLt
    have b := (code (k i)).isLt
    intro j mem
    rcases List.mem_cons.mp mem with rfl | rest
    · exact code_injective (Fin.ext (by omega))
    · exact ih (by omega) j rest

theorem window_number {ps : List Span} {h k : Heap}
    (eq : number h (cells ps) = number k (cells ps)) : window ps h = window ps k := by
  funext i
  simp only [window]
  split
  · rename_i seen
    obtain ⟨p,mem,hit⟩ := List.any_eq_true.mp seen
    have at_ : p.base ≤ i ∧ i < p.base+p.size := of_decide_eq_true hit
    exact number_injective eq i (cells_mem mem at_)
  · rfl

theorem nodup_length {l m : List Nat} (distinct : l.Nodup) (sub : ∀ x ∈ l, x ∈ m) :
    l.length ≤ m.length := by
  induction l generalizing m with
  | nil => simp
  | cons a l ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp distinct
    have mem := sub a (by simp)
    have le := ih (m := m.erase a) rest (fun x hx =>
      (List.mem_erase_of_ne (fun eq : x = a => fresh (by rw [← eq]; exact hx))).mpr
        (sub x (by simp [hx])))
    rw [List.length_erase_of_mem mem] at le
    have pos := List.length_pos_of_mem mem
    simp only [List.length_cons]
    omega

/-- Pigeonhole on an injection of an initial segment of the naturals. -/
theorem no_injection (n : Nat) (f : Nat → Nat) (bound : ∀ i, i ≤ n → f i < n)
    (inj : ∀ i j, i ≤ n → j ≤ n → f i = f j → i = j) : False := by
  have distinct : ((List.range (n+1)).map f).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ List.nodup_range
    intro a b ha hb ne eq
    exact ne (inj a b (by have := List.mem_range.mp ha; omega)
      (by have := List.mem_range.mp hb; omega) eq)
  have le := nodup_length (m := List.range n) distinct (fun x mem => by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
    exact List.mem_range.mpr (bound i (by have := List.mem_range.mp hi; omega)))
  simp only [List.length_map,List.length_range] at le
  omega

variable {α : Type}

/-- Readback from fixed spans distinguishes only finitely many states. -/
theorem readback_bounded (d : Image α) (f : Nat → Input α)
    (inj : ∀ i j, f i = f j → i = j) :
    ∃ i, i ≤ 257 ^ (cells d.regs).length ∧ machine d (d.init (f i)) ≠ f i := by
  refine Classical.byContradiction fun none => ?_
  have load : ∀ i, i ≤ 257 ^ (cells d.regs).length → machine d (d.init (f i)) = f i :=
    fun i hi => Classical.byContradiction fun ne => none ⟨i,hi,ne⟩
  refine no_injection (257 ^ (cells d.regs).length)
    (fun i => number (d.init (f i)) (cells d.regs)) (fun i _ => number_lt _ _) ?_
  intro i j hi hj eq
  apply inj
  rw [← load i hi,← load j hj]
  exact congrArg d.decode (window_number eq)

def deep (x : Input α) (n : Nat) : Input α :=
  {x with state := ({x.state.1 with depth := (n : Int)},x.state.2)}

theorem deep_injective (x : Input α) (i j : Nat) (eq : deep x i = deep x j) : i = j := by
  have h := congrArg (fun y : Input α => y.state.1.depth) eq
  exact Int.ofNat.inj h

/-- The storage premise of `SemanticsABI.steps` has no instance. -/
theorem storage_empty (d : Image α) (x : Input α) : ¬ Storage d := by
  intro law
  obtain ⟨i,_,bad⟩ := readback_bounded d (deep x) (deep_injective x)
  exact bad (law.load _)

/-- `SemanticsReached.Obligations` admits only finitely many reached states.
The bound depends on the fixed register footprint alone. -/
theorem reached_bounded (d : Image α) (m : SemanticsDecode.Model α SemanticsPending.Heap)
    (spec : InnerCompletion.Spec α) (ok : SemanticsReached.Obligations d m spec)
    (xs : List (Input α)) (distinct : xs.Nodup)
    (reached : ∀ t ∈ xs, ∃ name args e, SemanticsReached.Reached m name args t e) :
    xs.length ≤ 257 ^ (cells d.regs).length := by
  have load : ∀ t ∈ xs, machine d (d.init t) = t := by
    intro t mem
    obtain ⟨n,args,e,used⟩ := reached t mem
    exact (ok n args t e used).1
  have small : (xs.map fun t => number (d.init t) (cells d.regs)).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ distinct
    intro a b ha hb ne eq
    apply ne
    rw [← load a ha,← load b hb]
    exact congrArg d.decode (window_number eq)
  have le := nodup_length (m := List.range (257 ^ (cells d.regs).length)) small (fun x mem => by
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp mem
    exact List.mem_range.mpr (number_lt _ _))
  simpa only [List.length_map,List.length_range] using le

/-- An unbounded family of reached states refutes the obligations for every
image and every body relation. -/
theorem obligations_empty (d : Image α) (m : SemanticsDecode.Model α SemanticsPending.Heap)
    (spec : InnerCompletion.Spec α) (f : Nat → Input α) (inj : ∀ i j, f i = f j → i = j)
    (reached : ∀ i, ∃ name args e, SemanticsReached.Reached m name args (f i) e) :
    ¬ SemanticsReached.Obligations d m spec := by
  intro ok
  obtain ⟨i,_,bad⟩ := readback_bounded d f inj
  obtain ⟨n,args,e,used⟩ := reached i
  exact bad (ok n args (f i) e used).1

#print axioms readback_bounded
#print axioms storage_empty
#print axioms reached_bounded
#print axioms obligations_empty
end NiuePay.SemanticsFinite
