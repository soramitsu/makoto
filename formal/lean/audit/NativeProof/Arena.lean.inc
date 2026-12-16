/-!
Check a sequence of successful allocations and releases in a common
address space. The observer issues consecutive lifetime serials. Two
different serials may use the same bytes at different times. Bounds
refer to occupied bytes, so the exclusive end may be 2^64.
-/
namespace NativeProof.Arena

structure Block where
  serial : Nat
  base : Nat
  size : Nat
  deriving DecidableEq, Repr

inductive Event where
  | grant (b : Block)
  | free (b : Block)
  deriving DecidableEq, Repr

structure State where
  high : Nat
  live : List Block
  deriving DecidableEq, Repr

def empty : State := ⟨0, []⟩

abbrev Valid (b : Block) : Prop :=
  0 < b.base ∧ b.base % 8 = 0 ∧ 0 < b.size ∧ b.base + b.size ≤ 2^64

abbrev Apart (a b : Block) : Prop :=
  a.base + a.size ≤ b.base ∨ b.base + b.size ≤ a.base

abbrev Contains (b : Block) (p : Nat) : Prop :=
  b.base ≤ p ∧ p < b.base + b.size

structure Good (s : State) : Prop where
  once : s.live.Nodup
  checked : ∀ b ∈ s.live, Valid b ∧ 0 < b.serial ∧ b.serial ≤ s.high
  separate : ∀ a ∈ s.live, ∀ b ∈ s.live, a ≠ b → a.serial ≠ b.serial ∧ Apart a b

def step (s : State) : Event → Option State
  | .grant b =>
    if b.serial = s.high + 1 ∧ Valid b ∧ ∀ a ∈ s.live, Apart b a then
      some ⟨b.serial, b :: s.live⟩
    else none
  | .free b =>
    if b ∈ s.live then some ⟨s.high, s.live.erase b⟩ else none

def run (s : State) : List Event → Option State
  | [] => some s
  | e :: es => (step s e).bind (fun next => run next es)

variable {s t : State} {b : Block} {es : List Event}

theorem initial : Good empty := by
  constructor <;> simp [empty]

theorem unique (ok : Good s) {a : Block} {p : Nat}
    (ma : a ∈ s.live) (mb : b ∈ s.live) (ha : Contains a p) (hb : Contains b p) :
    a = b := by
  by_cases eq : a = b
  · exact eq
  · have disjoint := (ok.separate a ma b mb eq).2
    unfold Contains at ha hb
    unfold Apart at disjoint
    omega

theorem preserve (ok : Good s) {e : Event} (done : step s e = some t) : Good t := by
  cases e with
  | free b =>
    simp only [step] at done
    split at done
    · cases Option.some.inj done
      exact ⟨ok.once.erase b, fun a ha => ok.checked a (List.mem_of_mem_erase ha),
        fun a ha c hc => ok.separate a (List.mem_of_mem_erase ha) c (List.mem_of_mem_erase hc)⟩
    · contradiction
  | grant b =>
    simp only [step] at done
    split at done
    · rename_i condition
      obtain ⟨fresh, valid, away⟩ := condition
      cases Option.some.inj done
      have later (a : Block) (ha : a ∈ s.live) : b.serial ≠ a.serial := by
        have le := (ok.checked a ha).2.2
        omega
      constructor
      · exact List.nodup_cons.mpr ⟨fun mem => later b mem rfl, ok.once⟩
      · intro a ha
        change Valid a ∧ 0 < a.serial ∧ a.serial ≤ b.serial
        rcases List.mem_cons.mp ha with rfl | old
        · exact ⟨valid, by omega, Nat.le_refl _⟩
        · obtain ⟨checked, pos, le⟩ := ok.checked a old
          exact ⟨checked, pos, by omega⟩
      · intro a ha c hc ne
        rcases List.mem_cons.mp ha with rfl | ma <;> rcases List.mem_cons.mp hc with rfl | mc
        · exact (ne rfl).elim
        · exact ⟨later c mc, away c mc⟩
        · exact ⟨Ne.symm (later a ma), Or.symm (away a ma)⟩
        · exact ok.separate a ma c mc ne
    · contradiction

theorem safe (ok : Good s) (done : run s es = some t) : Good t := by
  induction es generalizing s with
  | nil => cases Option.some.inj done; exact ok
  | cons e es ih =>
    rw [run, Option.bind_eq_some_iff] at done
    obtain ⟨next, first, tail⟩ := done
    exact ih (preserve ok first) tail

theorem append (s : State) (xs ys : List Event) :
    run s (xs ++ ys) = (run s xs).bind (fun next => run next ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons e es ih => simp only [List.cons_append, run, ih, Option.bind_assoc]

theorem cut (ok : Good s) {xs ys : List Event} (done : run s (xs ++ ys) = some t) :
    ∃ mid, run s xs = some mid ∧ Good mid ∧ run mid ys = some t := by
  rw [append, Option.bind_eq_some_iff] at done
  obtain ⟨mid, pre, post⟩ := done
  exact ⟨mid, pre, safe ok pre, post⟩

run_cmd do
  checkNativeProofAxioms ``initial
  checkNativeProofAxioms ``unique
  checkNativeProofAxioms ``preserve
  checkNativeProofAxioms ``safe
  checkNativeProofAxioms ``append
  checkNativeProofAxioms ``cut

end NativeProof.Arena
