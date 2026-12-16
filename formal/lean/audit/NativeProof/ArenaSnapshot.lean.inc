import ArenaLifetime

/-!
A cleanup containing only releases is a certificate of the live set
just before destruction. Read any byte of any such allocation at the
stop. No ownership information from a later call is needed.
-/
namespace NativeProof.ArenaSnapshot
open Arena (Block Event State Good empty run step)
open ArenaBytes (blank applyEvent Represents)
open ArenaLifetime (access)

def frees (es : List Event) : List Block :=
  es.filterMap (fun e => match e with
    | .free b => some b
    | .grant _ => none)

abbrev OnlyFrees (es : List Event) := (frees es).map Event.free = es

theorem inventory {s : State} {bs : List Block} {n : Nat}
    (done : run s (bs.map Event.free) = some ⟨n, []⟩) :
    n = s.high ∧ bs.Perm s.live := by
  induction bs generalizing s with
  | nil =>
    have eq : s = ⟨n, []⟩ := Option.some.inj done
    subst s
    exact ⟨rfl, List.Perm.refl _⟩
  | cons b bs ih =>
    rw [List.map_cons, run, Option.bind_eq_some_iff] at done
    obtain ⟨next, first, rest⟩ := done
    rw [step] at first
    split at first
    · rename_i mem
      cases Option.some.inj first
      obtain ⟨high, same⟩ := ih rest
      exact ⟨high, (same.cons b).trans (List.perm_cons_erase mem).symm⟩
    · contradiction

-- In addition to a check on subranges, recover the exact byte owner
-- at every address, including the unused capacity of a bucket.
structure Snapshot (pre stop : List Event) (s : State) : Prop where
  reached : run empty pre = some s
  valid : Good s
  complete : (frees stop).Perm s.live
  image : Represents (pre.foldl applyEvent blank) s
  readable : ∀ b ∈ frees stop, access s b 0 b.size = some b.base

theorem before {pre stop : List Event} {n : Nat} (clean : OnlyFrees stop)
    (done : run empty (pre ++ stop) = some ⟨n, []⟩) :
    ∃ s, Snapshot pre stop s ∧ n = s.high ∧ run s stop = some ⟨n, []⟩ := by
  obtain ⟨s, reached, valid, close⟩ := Arena.cut Arena.initial done
  have complete := inventory (s := s) (bs := frees stop) (n := n) (by rw [clean, close])
  have initial : Represents blank empty := by simp [Represents, blank, empty]
  have image := (ArenaBytes.simulate Arena.initial initial reached).2
  refine ⟨s, ⟨reached, valid, complete.2, image, ?_⟩, complete.1, close⟩
  intro b mem
  have current := complete.2.mem_iff.mp mem
  have positive := (valid.checked b current).1.2.2.1
  simp [access, current, positive]

theorem owner {pre stop : List Event} {s : State} (snap : Snapshot pre stop s) (p : Nat) (b : Block) :
    pre.foldl applyEvent blank p = some b ↔ b ∈ frees stop ∧ Arena.Contains b p := by
  rw [snap.image, snap.complete.mem_iff]

theorem exclusive {pre stop : List Event} {s : State} (snap : Snapshot pre stop s)
    {b : Block} (mem : b ∈ frees stop) {i : Nat} (lt : i < b.size) :
    b.base + i < 2^64 ∧ pre.foldl applyEvent blank (b.base + i) = some b ∧
      ∀ a ∈ frees stop, Arena.Contains a (b.base + i) → a = b := by
  obtain ⟨_, _, bound, all⟩ :=
    ArenaLifetime.bytes snap.valid snap.image (snap.readable b mem)
  obtain ⟨owned, only⟩ := all i lt
  exact ⟨by omega, owned, fun a ma => only a (snap.complete.mem_iff.mp ma)⟩

run_cmd do
  checkNativeProofAxioms ``inventory
  checkNativeProofAxioms ``before
  checkNativeProofAxioms ``owner
  checkNativeProofAxioms ``exclusive

end NativeProof.ArenaSnapshot
