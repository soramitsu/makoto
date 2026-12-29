import DataGoalSound

/-! Existence of a common upper bound for a monotone predicate on
    bounded byte slices. No numeric running time is computed. -/
namespace Makoto.S1.HostLive.StaticFlow.Sequence
open Schema Raw Full
set_option autoImplicit false

private def alphabet : List Full.Value :=
  (List.range 256).map fun (n : Nat) => number n .U8

/-- A finite cover only used in the proof. -/
private def words : Nat → List (List Full.Value)
  | 0 => [[]]
  | n+1 => [] :: alphabet.flatMap fun b => (words n).map (b :: ·)

private theorem inAlphabet {p : Schema.Program} {x : Full.Value}
    (ok : Static.Has p false (.Int .U8) x) : x ∈ alphabet := by
  cases ok with
  | gap bad => contradiction
  | @number _ i valid =>
    simp [Data.inRange,Data.bits,Data.signed] at valid
    unfold alphabet
    exact List.mem_map.mpr ⟨i.toNat,List.mem_range.mpr (by omega),by
      rw [number,Int.toNat_of_nonneg valid.1]⟩

private theorem covered {p : Schema.Program} {xs : List Full.Value} {n : Nat}
    (size : xs.length ≤ n) (all : ∀ x ∈ xs, Static.Has p false (.Int .U8) x) :
    xs ∈ words n := by
  induction n generalizing xs with
  | zero =>
    have : xs = [] := List.length_eq_zero_iff.mp (by omega)
    simp [words,this]
  | succ n ih =>
    cases xs with
    | nil => exact .head _
    | cons x xs =>
      refine .tail _ (List.mem_flatMap.mpr ⟨x,inAlphabet (all _ (.head _)),?_⟩)
      rw [List.length_cons] at size
      exact List.mem_map.mpr ⟨xs,ih (by omega) (fun y h => all y (.tail _ h)),rfl⟩

private theorem maximum {α : Type} {eligible : α → Prop} {B : α → Nat → Prop}
    (mono : ∀ x m n, B x m → m ≤ n → B x n)
    (point : ∀ x, eligible x → ∃ m, B x m) (xs : List α) :
    ∃ n, ∀ x ∈ xs, eligible x → B x n := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons x xs ih =>
    obtain ⟨n,all⟩ := ih
    by_cases hx : eligible x
    · obtain ⟨m,here⟩ := point x hx
      refine ⟨max m n,?_⟩
      intro y hy ok
      rcases List.mem_cons.mp hy with rfl | inside
      · exact mono _ _ _ here (Nat.le_max_left _ _)
      · exact mono _ _ _ (all y inside ok) (Nat.le_max_right _ _)
    · refine ⟨n,?_⟩
      intro y hy ok
      rcases List.mem_cons.mp hy with rfl | inside
      · contradiction
      · exact all y inside ok

theorem uniformSlices {p : Schema.Program} {width : Nat} {eligible : Full.Value → Prop}
    {B : Full.Value → Nat → Prop}
    (typed : ∀ v, eligible v → Static.Has p false (.Slice (.Int .U8)) v)
    (limited : ∀ v, eligible v → v.children.length ≤ width)
    (mono : ∀ v m n, B v m → m ≤ n → B v n)
    (point : ∀ v, eligible v → ∃ m, B v m) :
    ∃ n, ∀ v, eligible v → B v n := by
  obtain ⟨n,all⟩ := maximum mono point ((words width).map (Full.Value.node .array))
  refine ⟨n,fun v ok => all v ?_ ok⟩
  have len := limited v ok
  cases typed v ok with
  | gap bad => contradiction
  | @slice _ xs _ bytes => exact List.mem_map.mpr ⟨xs,covered len bytes,rfl⟩

#print axioms uniformSlices
end Makoto.S1.HostLive.StaticFlow.Sequence
