import ProvenanceOrder
import ArenaLifetime

/-!
Generate physical events by keeping the result of each allocation
under its logical owner. A free looks up that binding, never a base
address. The allocator only supplies a base for each grant. It cannot
choose the serial, extent, or allocation to be freed.
-/
namespace NativeProof.ProvenanceBook
open Arena (Block Event State)
open ProvenanceOrder (Op Ordered Sized width)
open ProvenanceOwners (Owner)

abbrev Place := List Block → Nat → Option Nat

def Supplies (slots bound : Nat) (place : Place) : Prop :=
  ∃ inv : Block → Prop, ∀ (live : List Block) (size serial : Nat),
    (∀ b ∈ live, inv b) → live.length < slots → 0 < size → size ≤ bound →
    ∃ base, place live size = some base ∧ inv ⟨serial, base, size⟩ ∧
      Arena.Valid ⟨serial, base, size⟩ ∧ ∀ a ∈ live, Arena.Apart ⟨serial, base, size⟩ a

-- This bound counts the old and new bucket buffers simultaneously
-- until the old one is released. No pointer checks enter the bound.
def fits (bank : GrowHeap.Heap) (slots bound count : Nat) : List Op → Bool
  | [] => true
  | .grant a :: xs =>
    decide (count < slots ∧ width bank a ≤ bound) && fits bank slots bound (count+1) xs
  | .free _ :: xs => fits bank slots bound (count-1) xs

abbrev Book := List (Owner × Block)

def emit (bank : GrowHeap.Heap) (place : Place) (high : Nat) (book : Book) :
    List Op → Option (List Event)
  | [] => if book.isEmpty then some [] else none
  | .grant a :: xs => do
    guard (a ∉ book.map Prod.fst)
    let size := width bank a
    let base ← place (book.map Prod.snd) size
    let b : Block := ⟨high+1, base, size⟩
    let es ← emit bank place (high+1) ((a, b) :: book) xs
    return .grant b :: es
  | .free a :: xs => do
    let pair ← book.find? (fun p => p.1 == a)
    let es ← emit bank place high (book.erase pair) xs
    return .free pair.2 :: es

variable {bank : GrowHeap.Heap} {slots bound : Nat} {place : Place}
  {xs : List Op} {s : State} {book : Book} {live : List Owner}

private theorem resolve {a : Owner} {rest : List Owner}
    (names : (book.map Prod.fst).Perm (a :: rest))
    (blocks : (book.map Prod.snd).Perm s.live) :
    ∃ b, book.find? (fun p => p.1 == a) = some (a, b) ∧ b ∈ s.live ∧
      ((book.erase (a, b)).map Prod.fst).Perm rest ∧
      ((book.erase (a, b)).map Prod.snd).Perm (s.live.erase b) := by
  cases found : book.find? (fun p => p.1 == a) with
  | none =>
    obtain ⟨p, mem, eq⟩ := List.mem_map.mp (names.symm.subset (List.mem_cons_self ..))
    exact (List.find?_eq_none.mp found p mem (by simp [eq])).elim
  | some pair =>
    obtain ⟨q, b⟩ := pair
    have h := List.find?_some found
    have eq : q = a := eq_of_beq h
    subst q
    have mem := List.mem_of_find?_eq_some found
    have here : b ∈ s.live := blocks.subset (List.mem_map.mpr ⟨_, mem, rfl⟩)
    have split := List.perm_cons_erase mem
    exact ⟨b, rfl, here, ((split.map Prod.fst).symm.trans names).cons_inv,
      ((split.map Prod.snd).symm.trans (blocks.trans (List.perm_cons_erase here))).cons_inv⟩

private theorem materialize {inv : Block → Prop}
    (provide : ∀ (bs : List Block) (size serial : Nat),
      (∀ b ∈ bs, inv b) → bs.length < slots → 0 < size → size ≤ bound →
      ∃ base, place bs size = some base ∧ inv ⟨serial, base, size⟩ ∧
        Arena.Valid ⟨serial, base, size⟩ ∧ ∀ a ∈ bs, Arena.Apart ⟨serial, base, size⟩ a)
    (names : (book.map Prod.fst).Perm live)
    (blocks : (book.map Prod.snd).Perm s.live)
    (valid : ∀ b ∈ book.map Prod.snd, inv b)
    (order : Ordered live xs) (sizes : Sized bank xs)
    (room : fits bank slots bound live.length xs = true) :
    ∃ es n, emit bank place s.high book xs = some es ∧ Arena.run s es = some ⟨n, []⟩ := by
  induction xs generalizing s book live with
  | nil =>
    change live = [] at order
    subst live
    have nil := List.map_eq_nil_iff.mp names.eq_nil
    subst book
    have vacant := blocks.nil_eq
    refine ⟨[], s.high, rfl, ?_⟩
    exact congrArg (fun l => some (State.mk s.high l)) vacant.symm
  | cons op xs ih =>
    have later : Sized bank xs := fun a hit => sizes a (List.mem_cons_of_mem _ hit)
    cases op with
    | grant a =>
      simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at room
      obtain ⟨⟨count, size⟩, tail⟩ := room
      have fresh : a ∉ book.map Prod.fst := fun hit => order.1 (names.subset hit)
      have length : (book.map Prod.snd).length = live.length := by
        rw [← names.length_eq, List.length_map, List.length_map]
      obtain ⟨base, picked, good, ok, apart⟩ :=
        provide _ _ (s.high+1) valid (by rwa [length]) (sizes a (List.mem_cons_self ..)).1 size
      let b : Block := ⟨s.high+1, base, width bank a⟩
      let next : State := ⟨s.high+1, b :: s.live⟩
      have issued : Arena.step s (.grant b) = some next :=
        if_pos ⟨rfl, ok, fun p hp => apart p (blocks.symm.subset hp)⟩
      obtain ⟨es, n, done, ran⟩ :=
        ih (book := (a, b) :: book) (s := next) (names.cons a) (blocks.cons b)
          (by
            intro p hp
            rcases List.mem_cons.mp hp with rfl | old
            · exact good
            · exact valid _ old) order.2 later tail
      refine ⟨.grant b :: es, n, ?_, by rw [Arena.run, issued, Option.bind_some, ran]⟩
      change emit bank place (s.high+1) ((a, ⟨s.high+1, base, width bank a⟩) :: book) xs = _ at done
      simp [emit, guard, fresh, picked, done, b]
    | free a =>
      obtain ⟨rest, same, tail⟩ := order
      obtain ⟨b, found, hit, ids, bs⟩ := resolve (names.trans same) blocks
      let next : State := ⟨s.high, s.live.erase b⟩
      have removed : Arena.step s (.free b) = some next := if_pos hit
      have length : live.length - 1 = rest.length := by simp [same.length_eq]
      rw [fits, length] at room
      obtain ⟨es, n, done, ran⟩ := ih (s := next) ids bs
        (fun p hp => valid p (blocks.symm.subset (List.mem_of_mem_erase (bs.subset hp))))
        tail later room
      refine ⟨.free b :: es, n, ?_, by rw [Arena.run, removed, Option.bind_some, ran]⟩
      change emit bank place s.high _ xs = _ at done
      simp [emit, found, done]

theorem generate (allocator : Supplies slots bound place) (order : Ordered [] xs)
    (sizes : Sized bank xs) (room : fits bank slots bound 0 xs = true) :
    ∃ es n, emit bank place 0 [] xs = some es ∧
      Arena.run Arena.empty es = some ⟨n, []⟩ ∧ ArenaBytes.allowed ArenaBytes.blank es ∧
      es.foldl ArenaBytes.applyEvent ArenaBytes.blank = ArenaBytes.blank := by
  obtain ⟨inv, provide⟩ := allocator
  obtain ⟨es, n, done, ran⟩ := materialize (s := Arena.empty) (book := [])
    provide (.refl _) (.refl _) (by simp) order sizes room
  exact ⟨es, n, done, ran, ArenaBytes.closed ran⟩

run_cmd checkNativeProofAxioms ``generate

end NativeProof.ProvenanceBook
