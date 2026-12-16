import ArenaLifetime
import PlainEdit

/-!
An allocation serial and the pointer word of a vector have different
meanings. Recover the current address from the live binding, then
forget the serial. Access through the physical heap uses the pointer
alone. Both lookup directions are justified by the arena invariant.
-/
namespace NativeProof.PlainLayout
open Arena (Block State Good)
open PlainEdit (translate ValidImage)
open TableABI (Stored pack word)
open PayloadC (Raw owner)
open PayloadPool (names Owns)
open GrowHeap (Heap)

def base (s : State) (p : Nat) :=
  ((s.live.find? (fun b => b.serial == p)).map Block.base).getD 0

def heap (s : State) (bank : Heap) : Heap := fun addr => do
  let b ← s.live.find? (fun b => b.base == addr)
  bank b.serial

abbrev Resident (s : State) (bank : Heap) (p : Nat) :=
  ∃ b ∈ s.live, b.serial = p ∧ (bank p).map List.length = some b.size

variable {s : State} {b : Block} {bank pool : Heap} {ds : List Raw}
  {d : Raw} {v : GetAllocation.Bytes} {p q : Nat}

theorem address (ok : Good s) (mem : b ∈ s.live) : base s b.serial = b.base := by
  unfold base
  cases found : s.live.find? (fun a => a.serial == b.serial) with
  | none => exact (List.find?_eq_none.mp found b mem (by simp)).elim
  | some a =>
    have hit := List.find?_some found
    have same : a.serial = b.serial := eq_of_beq hit
    by_cases eq : a = b
    · subst a; rfl
    exact ((ok.separate _ (List.mem_of_find?_eq_some found) _ mem eq).1 same).elim

theorem resolve (ok : Good s) (mem : b ∈ s.live) (bank : Heap) :
    heap s bank b.base = bank b.serial := by
  unfold heap
  cases found : s.live.find? (fun a => a.base == b.base) with
  | none => exact (List.find?_eq_none.mp found b mem (by simp)).elim
  | some a =>
    have hit := List.find?_some found
    have same : a.base = b.base := eq_of_beq hit
    have live := List.mem_of_find?_eq_some found
    have pa := (ok.checked _ live).1.2.2.1
    have pb := (ok.checked _ mem).1.2.2.1
    have eq := Arena.unique (p := b.base) ok live mem
      (by unfold Arena.Contains; omega) (by unfold Arena.Contains; omega)
    subst a
    rfl

theorem injective (ok : Good s) (left : Resident s bank p) (right : Resident s bank q)
    (same : base s p = base s q) : p = q := by
  obtain ⟨a, ha, rfl, _⟩ := left
  obtain ⟨b, hb, rfl, _⟩ := right
  rw [address ok ha, address ok hb] at same
  have pa := (ok.checked _ ha).1.2.2.1
  have pb := (ok.checked _ hb).1.2.2.1
  exact congrArg Block.serial (Arena.unique (p := b.base) ok ha hb
    (by unfold Arena.Contains; omega) (by unfold Arena.Contains; omega))

theorem owned (ok : Good s) (mem : b ∈ s.live) :
    base s b.serial ≠ 0 ∧ base s b.serial < 2^64 := by
  rw [address ok mem]
  obtain ⟨pos, _, nonempty, room⟩ := (ok.checked _ mem).1
  omega

-- This translates only the pointer. Even a zero-length vector with
-- spare capacity has a live binding. A sentinel has no such obligation.
theorem translated (ok : Good s) (stored : Stored bank v d)
    (active : ∀ p, owner d = some p → Resident s bank p) :
    Stored (heap s bank) v (translate (base s) d) ∧
    owner (translate (base s) d) = (owner d).map (base s) := by
  obtain ⟨p, n, c, rfl, fit, room, limit, data⟩ := stored
  have key := PayloadC.name (n := n) fit limit
  rcases data with ⟨zero, nil⟩ | ⟨nonzero, _, bytes, lookup, size, read⟩
  · rw [if_pos zero] at key
    rw [PlainEdit.unchanged _ key, key]
    exact ⟨⟨p, n, c, rfl, fit, room, limit, .inl ⟨zero, nil⟩⟩, rfl⟩
  · rw [if_neg nonzero] at key
    obtain ⟨a, live, serial, _⟩ := active _ key
    subst p
    obtain ⟨pos, small⟩ := owned ok live
    have erased : translate (base s) (pack a.serial n c) = pack (base s a.serial) n c := by
      rw [translate, key]
      simp only [pack, List.drop_left' (show (word 8 a.serial).length = 8 from rfl)]
    rw [erased, key, PayloadC.name small limit, if_neg nonzero]
    refine ⟨⟨_, _, _, rfl, small, room, limit, .inr ⟨nonzero, pos, bytes, ?_, size, read⟩⟩, rfl⟩
    rw [address ok live, resolve ok live, lookup]

theorem arguments (ok : Good s) (owns : Owns bank pool ds)
    (here : ∀ p ∈ names ds, Resident s bank p) :
    ValidImage bank (heap s bank) (base s) ds ∧
    (names (ds.map (translate (base s)))).Nodup := by
  have each (d : Raw) (mem : d ∈ ds) (p : Nat) (hit : owner d = some p) :=
    here p (List.mem_filterMap.mpr ⟨d, mem, hit⟩)
  refine ⟨fun d mem v stored => (translated ok stored (each d mem)).1, ?_⟩
  have eq : names (ds.map (translate (base s))) = (names ds).map (base s) := by
    have facts (d : Raw) (mem : d ∈ ds) :
        owner (translate (base s) d) = (owner d).map (base s) := by
      obtain ⟨_, stored⟩ := owns.stored d mem
      exact (translated ok stored (each d mem)).2
    clear each here owns
    induction ds with
    | nil => rfl
    | cons d ds ih =>
      have tail := ih (fun r hr => facts r (List.mem_cons_of_mem _ hr))
      unfold names at tail ⊢
      rw [List.map_cons, List.filterMap_cons, facts d (List.mem_cons_self ..), List.filterMap_cons]
      cases owner d <;> simp [tail]
  rw [eq]
  exact List.pairwise_map.mpr (owns.distinct.imp_of_mem fun {a b} ha hb ne same =>
    ne (injective ok (here a ha) (here b hb) same))

run_cmd do
  checkNativeProofAxioms ``address
  checkNativeProofAxioms ``resolve
  checkNativeProofAxioms ``injective
  checkNativeProofAxioms ``owned
  checkNativeProofAxioms ``translated
  checkNativeProofAxioms ``arguments

end NativeProof.PlainLayout
