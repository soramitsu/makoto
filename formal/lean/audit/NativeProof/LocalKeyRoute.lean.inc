import TransferOrigin

/-!
A bucket entry contains a key in its first 24 bytes and a value in the
next 24. Preserve one origin per descriptor through replacement
and overlapping moves in the same allocation. Occupied bytes have to
belong to live storage, so a fresh lifetime never inherits a retired descriptor.
-/
namespace NativeProof.LocalKeyRoute
open Arena (State Good Event Block Contains step run)
open TransferOrigin (Map Stream assign retire)
open TransferRange (Sample Safe)
open TransferPlan (Op plan)

def shift (value : Bool) : Nat := if value then 24 else 0

-- A key selects the first half of an append. A value selects the
-- second half of an append or a replacement. One assignment accounts
-- for all 24 bytes, including the descriptor of an empty vector.
def Uniform (ts : Stream) (m : Map) (p : Nat) (value : Bool) : Prop :=
  m p ≠ none →
    ∃ i k ops a, ts[i]? = some ops ∧ ops[k]? = some a ∧
      (a.kind = 1 ∨ value = true ∧ a.kind = 2) ∧
      ∀ j, j < 24 → m (p+j) = some ⟨i,k, j + (if a.kind = 1 then shift value else 0)⟩

structure Valid (ts : Stream) (s : State) (m : Map) : Prop where
  resident : ∀ p, m p ≠ none → ∃ b ∈ s.live, Contains b p
  fields : ∀ b ∈ s.live, ∀ j : Nat, j*48+48 ≤ b.size →
    ∀ v, Uniform ts m (b.base+j*48 + shift v) v

variable {ts : Stream} {s t : State} {m read : Map} {b : Block}
  {i k n off p q : Nat} {op : Op} {a : Sample} {ops : List Sample}

theorem initial (ts : Stream) : Valid ts Arena.empty (fun _ => none) :=
  ⟨fun _ h => (h rfl).elim, fun _ h => (List.not_mem_nil h).elim⟩

theorem carry {v : Bool} (src : Uniform ts m p v) (same : ∀ j, j < 24 → read (q+j) = m (p+j)) :
    Uniform ts read q v := by
  intro seen
  have first : read q = m p := same 0 (by decide)
  obtain ⟨i, k, ops, a, row, atOp, kind, within⟩ := src (first ▸ seen)
  exact ⟨i, k, ops, a, row, atOp, kind, fun j hj => (same j hj).trans (within j hj)⟩

theorem event {e : Event} (ok : Good s) (valid : Valid ts s m)
    (done : step s e = some t) : Valid ts t (retire m e) := by
  cases e with
  | grant b =>
    simp only [step] at done
    split at done
    · rename_i paid
      cases Option.some.inj done
      constructor
      · intro p seen
        obtain ⟨c, live, here⟩ := valid.resident p seen
        exact ⟨c, List.mem_cons_of_mem _ live, here⟩
      · intro c live j size v
        rcases List.mem_cons.mp live with rfl | old
        · intro seen
          obtain ⟨a, active, inside⟩ := valid.resident _ seen
          have gap := paid.2.2 a active
          unfold Arena.Apart at gap
          unfold Contains at inside
          have small : shift v ≤ 24 := by cases v <;> decide
          omega
        · exact valid.fields _ old j size v
    · contradiction
  | free b =>
    simp only [step] at done
    split at done
    · rename_i had
      cases Option.some.inj done
      constructor
      · intro p seen
        simp only [retire] at seen
        split at seen
        · exact (seen rfl).elim
        · rename_i outside
          obtain ⟨a, live, inside⟩ := valid.resident p seen
          have ne : a ≠ b := fun eq => outside (eq ▸ inside)
          exact ⟨a, ok.once.mem_erase_iff.mpr ⟨ne, live⟩, inside⟩
      · intro a active j size v
        obtain ⟨ne, live⟩ := ok.once.mem_erase_iff.mp active
        have gap := (ok.separate a live b had ne).2
        unfold Arena.Apart at gap
        apply carry (valid.fields a live j size v)
        intro x lt
        have small : shift v ≤ 24 := by cases v <;> decide
        exact if_neg (by omega)
    · contradiction

theorem events {es : List Event} (ok : Good s) (valid : Valid ts s m)
    (ran : run s es = some t) : Valid ts t (es.foldl retire m) := by
  induction es generalizing s m with
  | nil => cases Option.some.inj ran; exact valid
  | cons e es ih =>
    rw [run, Option.bind_eq_some_iff] at ran
    obtain ⟨u, next, tail⟩ := ran
    exact ih (Arena.preserve ok next) (event ok valid next) tail

def put (m : Map) (p n : Nat) (read : Map) : Map :=
  fun x => if p ≤ x ∧ x < p+n then read (x-p) else m x

-- The destination is either exactly one value, or a whole number of
-- entries beginning with a key. A zero-width shift is covered too.
def Window (ts : Stream) (off n : Nat) (read : Map) : Prop :=
  (off % 48 = 24 ∧ n = 24 ∧ Uniform ts read 0 true) ∨
  (off % 48 = 0 ∧ n % 48 = 0 ∧
    ∀ j : Nat, j*48+48 ≤ n → ∀ v, Uniform ts read (j*48 + shift v) v)

theorem placed (ok : Good s) (valid : Valid ts s m) (live : b ∈ s.live)
    (addr : p = b.base+off) (fits : off+n ≤ b.size) (legal : Window ts off n read) :
    Valid ts s (put m p n read) := by
  constructor
  · intro x seen
    unfold put at seen
    split at seen
    · exact ⟨b, live, by unfold Contains; omega⟩
    · exact valid.resident _ seen
  · intro c present j size v
    have small : shift v ≤ 24 := by cases v <;> decide
    by_cases away : c.base+j*48 + shift v + 24 ≤ p ∨ p+n ≤ c.base+j*48 + shift v
    · apply carry (valid.fields c present j size v)
      intro x lt
      exact if_neg (by omega)
    have same : c = b := by
      apply Classical.byContradiction
      intro ne
      have gap := (ok.separate c present b live ne).2
      unfold Arena.Apart at gap
      omega
    subst c
    rcases legal with ⟨start, width, value⟩ | ⟨start, width, keys⟩
    · have replaced : v = true := by
        cases v with
        | true => rfl
        | false =>
          simp only [shift, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at away
          omega
      subst v
      have shiftVal : shift true = 24 := rfl
      apply carry value
      intro x lt
      rw [put, if_pos (by omega)]
      congr 1
      omega
    have position : ∃ k : Nat, j*48 = off+k*48 ∧ k*48+48 ≤ n := by
      refine ⟨j - off / 48, ?_⟩
      omega
    obtain ⟨k, atKey, bound⟩ := position
    apply carry (keys k bound v)
    intro x lt
    rw [put, if_pos (by omega)]
    congr 1
    omega

def legal (op : Op) : Bool :=
  decide (op.kind = 3 ∨ op.kind = 5 ∨
    (op.dst ≠ 0 ∧
      ((op.kind = 2 ∧ op.dstOff % 48 = 24 ∧ op.owners.length = 1) ∨
       (op.dstOff % 48 = 0 ∧
         ((op.kind = 1 ∧ op.owners.length = 2) ∨
          (op.kind ≠ 1 ∧ op.kind ≠ 2 ∧ op.src ≠ 0 ∧ op.srcOff % 48 = 0 ∧
            op.owners.length % 2 = 0))))))

theorem geometry : plan.flatten.all legal = true := by decide +kernel

theorem written (ok : Good s) (valid : Valid ts s m) (layout : legal op = true)
    (safe : Safe s op a) (row : ts[i]? = some ops) (atOp : ops[k]? = some a) :
    Valid ts s (assign m i k a) := by
  have kind := safe.checked.1
  rcases of_decide_eq_true layout with save | save | ⟨dst, shape⟩
  · simpa [assign, TransferImage.localResult, kind, save] using valid
  · simpa [assign, TransferImage.localResult, kind, save] using valid
  unfold assign
  split
  · exact valid
  have toLive := safe.toLive
  rw [TransferRange.Owned, if_neg dst] at toLive
  obtain ⟨b, live, _, addr, size, _⟩ := toLive
  have width := safe.size
  rw [← safe.checked.2.2.1]
  rcases shape with ⟨tag, offset, len⟩ | ⟨offset, pair⟩
  · have mode : TransferImage.localSource a = true := by simp [TransferImage.localSource, kind, tag]
    rw [if_pos mode]
    apply placed (read := fun x => some ⟨i,k,x⟩) ok valid live addr size
    refine .inl ⟨offset, by omega, ?_⟩
    intro _
    exact ⟨i,k,ops,a,row,atOp,.inr ⟨rfl,kind.trans tag⟩,fun _ _ => by simp [kind, tag]⟩
  rcases pair with ⟨tag, len⟩ | ⟨one, two, src, origin, even⟩
  · have mode : TransferImage.localSource a = true := by simp [TransferImage.localSource, kind, tag]
    rw [if_pos mode]
    apply placed (read := fun x => some ⟨i,k,x⟩) ok valid live addr size
    refine .inr ⟨offset, by omega, ?_⟩
    intro j bound v _
    obtain rfl : j = 0 := by omega
    exact ⟨i,k,ops,a,row,atOp,.inl (kind.trans tag),fun x _ => by simp [kind, tag, Nat.add_comm x]⟩
  · have mode : TransferImage.localSource a = false := by simp [TransferImage.localSource, kind, one, two]
    rw [if_neg (by simp [mode])]
    have fromLive := safe.fromLive
    rw [TransferRange.Owned, if_neg src] at fromLive
    obtain ⟨c, present, _, start, room, _⟩ := fromLive
    apply placed (read := fun x => m (a.src+x)) ok valid live addr size
    refine .inr ⟨offset, by omega, ?_⟩
    intro j bound v
    apply carry (valid.fields c present (op.srcOff/48+j) (by omega) v)
    intro x lt
    dsimp
    congr 1
    omega

run_cmd do
  checkNativeProofAxioms ``initial
  checkNativeProofAxioms ``carry
  checkNativeProofAxioms ``event
  checkNativeProofAxioms ``events
  checkNativeProofAxioms ``placed
  checkNativeProofAxioms ``geometry
  checkNativeProofAxioms ``written

end NativeProof.LocalKeyRoute
