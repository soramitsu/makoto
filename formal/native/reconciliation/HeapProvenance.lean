import HeapAccess

/-! Rooted ownership and frame across allocation changes. A snapshot
records the parent allocation, not the offset of its child pointer.
Every edge therefore requires a checked header range in that parent.
The monitor remains responsible for binding edges to actual fields.
The memory operation below retains surviving bytes and takes all new
bytes from an explicit input, whose contents are unconstrained. -/
namespace NiuePay.HeapProvenance
open HeapSafety HeapLayout HeapEpoch HeapAccess
set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- Paths start at the actual static row for the owner. Each edge
consumes its one-based parent reference and strictly increases the kind. -/
inductive Rooted (t : Table) (owner : Nat) : Nat → Prop
  | root : owner < 1391 → Root owner (row t owner) → Rooted t owner owner
  | child {i j : Nat} : Rooted t owner j → j < i → i < t.count →
      (row t i).parent = j+1 → (row t i).owner = owner →
      (row t j).kind < (row t i).kind → 16 ≤ (row t j).bytes → Rooted t owner i

variable {t u v : Table} {i j o p id a n k : Nat} {x y : Region}

theorem rooted (ok : accept t = true) (hi : i < t.count) :
    Rooted t (row t i).owner i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases static : i < 1391
    · have h := (roots ok static).2
      rw [h.2.1]
      exact .root static h
    obtain ⟨j,lt,reference,owner,kind,space⟩ := parent ok hi (by omega)
    have ancestor := ih j lt (Nat.lt_trans lt hi)
    rw [owner] at ancestor
    exact .child ancestor lt hi reference rfl kind space

theorem canonical (h : Rooted t o i) : (row t i).owner = o := by
  cases h with
  | root _ r => exact r.2.1
  | child _ _ _ _ r _ _ => exact r

theorem oneRoot (left : Rooted t o i) (right : Rooted t p i) : o = p :=
  (canonical left).symm.trans (canonical right)

/-- A 16-byte header at any checked offset in a parent is readable
with that parent's allocation identity and the child's owner. -/
theorem header (ok : accept t = true) (hi : i < t.count) (dyn : 1391 ≤ i) :
    ∃ j, j < i ∧ (row t i).parent = j+1 ∧ Rooted t (row t i).owner j ∧
      16 ≤ (row t j).bytes ∧
      ∀ offset, offset + 16 ≤ (row t j).bytes →
        let addr := (row t j).base+offset
        redeem (regions t) (row t i).owner (row t j).id addr 16 = some addr := by
  obtain ⟨j,lt,ref,own,_,space⟩ := parent ok hi dyn
  have hj := Nat.lt_trans lt hi
  have mem : row t j ∈ regions t := membership.mpr ⟨j,hj,rfl⟩
  refine ⟨j,lt,ref,own ▸ rooted ok hj,space,?_⟩
  intro offset within
  refine redeemed.mpr ⟨rfl,_,mem,rfl,own,?_⟩
  have eq := (reserved ok mem).1
  unfold Inside
  omega

theorem authorized (ok : accept t = true) (hi : i < t.count) :
    let r := row t i
    redeem (regions t) r.owner r.id r.base r.size = some r.base := by
  have h : row t i ∈ regions t := membership.mpr ⟨i,hi,rfl⟩
  have exactWindow := reserved ok h
  have good := (valid ok).fits _ h
  refine redeemed.mpr ⟨rfl,_,h,rfl,rfl,?_⟩
  unfold Good at good
  unfold Inside
  omega

theorem earlier (change : Follows t u) (known : id ≤ t.high)
    (hit : redeem (regions u) o id a n = some p) :
    redeem (regions t) o id a n = some p := by
  obtain ⟨rfl,y,hy,rfl,rfl,inside⟩ := redeemed.mp hit
  obtain ⟨x,hx,keep⟩ := change.known y hy known
  refine redeemed.mpr ⟨rfl,x,hx,keep.1,keep.2.1,?_⟩
  unfold Inside at *
  unfold Stable at keep
  omega

def install (t u : Table) (saved incoming : Memory) : Memory :=
  fun byte => if (regions u).any (fun r => decide (r.id ≤ t.high ∧ Inside r byte 1))
    then saved byte else incoming byte

theorem preserve (saved incoming : Memory) (known : id ≤ t.high)
    (hit : redeem (regions u) o id a n = some p) (hi : k < n) :
    install t u saved incoming (p+k) = saved (p+k) := by
  obtain ⟨_,r,mem,rfl,_,inside⟩ := redeemed.mp hit
  apply if_pos
  simp only [List.any_eq_true,decide_eq_true_eq]
  refine ⟨r,mem,known,?_⟩
  unfold Inside at *
  omega

theorem fresh (saved incoming : Memory) (ok : accept u = true) (new : t.high < id)
    (hit : redeem (regions u) o id a n = some p) (hi : k < n) :
    install t u saved incoming (p+k) = incoming (p+k) := by
  obtain ⟨_,r,mem,rfl,_,inside⟩ := redeemed.mp hit
  apply if_neg
  simp only [List.any_eq_true,decide_eq_true_eq]
  rintro ⟨s,hs,old,within⟩
  have eq := unique (valid ok) mem hs inside within hi (show 0 < 1 by decide) (by omega)
  subst s
  omega

/-- Each edge executes all stores in the old table, then installs a
new snapshot. No store is allowed to write the protected owner. -/
inductive Steps (owner : Nat) (first : Table) (before : Memory) : Table → Memory → Prop
  | base : Steps owner first before first before
  | next {old new : Table} {saved after : Memory} {log : List Store} :
      Steps owner first before old saved → accept old = true → accept new = true →
      Follows old new → run (regions old) saved log = some after →
      (∀ s ∈ log, s.owner ≠ owner) → (incoming : Memory) →
      Steps owner first before new (install old new after incoming)

variable {before after : Memory}

theorem follows (path : Steps o t before u after) : Follows t u := by
  induction path with
  | base => exact same _
  | next _ _ _ change _ _ _ ih => exact transitive ih change

theorem persistent (path : Steps o t before u after) (known : id ≤ t.high)
    (hit : redeem (regions u) o id a n = some p) (hi : k < n) :
    after (p+k) = before (p+k) := by
  induction path with
  | base => rfl
  | next prior safe _ change done other incoming ih =>
    have seen := Nat.le_trans known (follows prior).high
    have prev := earlier change seen hit
    exact (preserve _ incoming seen hit hi).trans
      ((outside (valid safe) done other (live prev) hi).trans (ih prev))

#print axioms rooted
#print axioms canonical
#print axioms oneRoot
#print axioms header
#print axioms authorized
#print axioms earlier
#print axioms preserve
#print axioms fresh
#print axioms follows
#print axioms persistent
end NiuePay.HeapProvenance
