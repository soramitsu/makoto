import ForestSyntax
import ChainBody
import ChainBorrow
import ChainAllocator
import DynamicLocal
import DynamicRun

/-! The first n locals are independently sized arrays. Above those roots
a block changes only its scratch interval. Each changed scratch slot is
scalar, so a successful block cannot leave behind an owned payload. -/
namespace Makoto.S1.Forest

abbrev Roots := Nat → List Value

def Bytes (xs : List Value) := ∀ v ∈ xs, ∃ x : Int, v = .num .u8 x ∧ Ty.u8.Fits x

structure State (ns : List Nat) (s : Frame) (a : Roots) : Prop where
  root : ∀ i, i < ns.length → s i = some (.array (a i))
  len : ∀ i, i < ns.length → (a i).length = size ns i
  typed : ∀ i, i < ns.length → Bytes (a i)

structure Delta (n lo hi : Nat) (s t : Frame) : Prop where
  off : ∀ j, n ≤ j → (j < lo ∨ hi ≤ j) → t j = s j
  scalar : ∀ j, n ≤ j → t j = s j ∨ ∃ v : Scalar, t j = some (.scalar v)

variable {ns : List Nat} {a : Roots} {s t u : Frame} {i j n l h p q : Nat}
  {xs : List Value} {v : Value}

theorem Bytes.live (typed : Bytes xs) (mode : Access) :
    ∀ y ∈ xs, y.allowed mode = true := by
  intro y mem
  obtain ⟨_,rfl,_⟩ := typed y mem
  cases mode <;> rfl

theorem Bytes.set (typed : Bytes xs) (i : Nat)
    (ok : ∃ x : Int, v = .num .u8 x ∧ Ty.u8.Fits x) : Bytes (xs.set i v) := by
  intro y mem
  rcases List.mem_or_eq_of_mem_set mem with h | rfl
  · exact typed y h
  exact ok

theorem State.agree (base : State ns s a) (same : ∀ j, j < ns.length → t j = s j) :
    State ns t a :=
  ⟨fun i lt => (same i lt).trans (base.root i lt),base.len,base.typed⟩

theorem State.slot (base : State ns s a) (value : Option Value) (pos : ns.length ≤ i) :
    State ns (setSlot s i value) a :=
  base.agree fun _ _ => slot_frame _ _ (by omega)

theorem Delta.refl : Delta n l h s s := ⟨fun _ _ _ => rfl,fun _ _ => .inl rfl⟩

theorem Delta.trans (a : Delta n l h s t) (b : Delta n l h t u) : Delta n l h s u := by
  refine ⟨fun j pos off => (b.off j pos off).trans (a.off j pos off),?_⟩
  intro k pos
  rcases b.scalar k pos with eq | scalar
  · rw [eq]
    exact a.scalar k pos
  exact .inr scalar

theorem Delta.widen (a : Delta n l h s t) (lower : p ≤ l) (upper : h ≤ q) :
    Delta n p q s t := ⟨fun j pos off => a.off j pos (by omega),a.scalar⟩

theorem Delta.slot (s : Frame) (value : Scalar) (lo : l ≤ i) (hi : i < h) :
    Delta n l h s (setSlot s i (some (.scalar value))) := by
  refine ⟨fun _ _ _ => slot_frame _ _ (by omega),?_⟩
  intro k _
  by_cases same : k = i
  · exact .inr ⟨value,if_pos same⟩
  exact .inl (slot_frame _ _ same)

theorem size_small (tiny : ∀ n ∈ ns, n ≤ 65535) (i : Nat) : size ns i < 2^64 := by
  unfold size
  cases h : ns[i]? with
  | none => decide
  | some k =>
    have := tiny k (List.mem_of_getElem? h)
    change k < 2^64
    omega

end Makoto.S1.Forest
