import PushAddress

/-!
A store changes only its one or eight indexed bytes. The correspondence
includes every reserved byte, with none for uninitialized memory. In
particular a later refill cannot depend on an invented zero-filled tail.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Pusher
open NiuePay.Batch ColumnMemory
open DeltaStream (shape)
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option format.width 200

def Mirrors (m : Memory) (v : Vectors) (b : Bases) :=
  ∀ c, c < 8 → ∀ q, (allocation v b c).contains q →
    m q = (v c).bytes (q.toNat - (b c).toNat)

local instance (a : Region) (q : Word) : Decidable (a.contains q) := by
  unfold Region.contains
  infer_instance

def putBytes (m : Memory) (dst : Word) (r : Row) (c : Nat) : Memory := fun q =>
  if (Region.mk dst (stride (wide c))).contains q then
    some (rowByte r c (q.toNat-dst.toNat))
  else m q

def paint (m : Memory) (v : Vectors) (b : Bases) (r : Row) : Nat → Memory
  | 0 => m
  | n+1 => putBytes (paint m v b r n) (target v b n) r n

variable {v : Vectors} {b : Bases} {m : Memory} {r : Row} {c : Nat} {q : Word}

private theorem inside (ok : spare v = true) (s : Safe v b r c) (hc : c < 8)
    (hit : (Region.mk (target v b c) (stride (wide c))).contains q) :
    (allocation v b c).contains q := by
  have span := Nat.mul_le_mul_right (stride (wide c)) ((spareEq v).mp ok c hc)
  rw [Nat.succ_mul] at span
  simp only [Region.contains,Region.stop,allocation,s.start] at hit ⊢
  omega

private theorem same (a : Allocated v b) (ok : spare v = true)
    (r : Row) (hc : c < 8) (hit : (allocation v b c).contains q)
    (prior : m q = (v c).bytes (q.toNat - (b c).toNat)) :
    putBytes m (target v b c) r c q =
      (append stores v r c).bytes (q.toNat - (b c).toNat) := by
  have s := safe a ok r c hc
  have lo : (b c).toNat ≤ q.toNat := hit.1
  simp only [putBytes,Region.contains,Region.stop,s.start,each v r c hc,push,
    noGrowth ok c hc,prior]
  split
  · rename_i h
    rw [if_pos (by omega),Nat.sub_sub]
  · rw [if_neg (by omega)]

private theorem after (a : Allocated v b) (ok : spare v = true)
    (origin : Mirrors m v b) (r : Row) (n : Nat) (hn : n ≤ 8)
    (hc : c < 8) (hit : (allocation v b c).contains q) :
    paint m v b r n q =
      if c < n then (append stores v r c).bytes (q.toNat - (b c).toNat) else m q := by
  induction n with
  | zero => rw [paint,if_neg (by omega)]
  | succ n ih =>
    have prev := ih (by omega)
    rw [paint]
    by_cases eq : c = n
    · subst n
      rw [if_neg (by omega)] at prev
      rw [if_pos (by omega)]
      exact same a ok r hc hit (prev.trans (origin c hc q hit))
    · have miss : ¬(Region.mk (target v b n) (stride (wide n))).contains q := by
        intro here
        exact away (a.apart c hc n hn eq) hit (inside ok (safe a ok r n hn) hn here)
      rw [putBytes,if_neg miss,prev]
      split <;> split <;> first | rfl | omega

theorem painted (a : Allocated v b) (ok : spare v = true)
    (origin : Mirrors m v b) (r : Row) :
    Mirrors (paint m v b r 8) (append stores v r) b := by
  intro c hc q hit
  have eq : allocation (append stores v r) b c = allocation v b c := by
    rw [allocation,(safe a ok r c hc).stable]; rfl
  rw [eq] at hit
  rw [after a ok origin r 8 (by decide) hc hit,if_pos hc]

theorem untouched (m : Memory) (v : Vectors) (b : Bases) (r : Row) (n : Nat)
    (miss : ∀ c, c < n → ¬(Region.mk (target v b c) (stride (wide c))).contains q) :
    paint m v b r n q = m q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [paint,putBytes,if_neg (miss n (by omega))]
    exact ih fun c hc => miss c (by omega)

theorem exposed {old : Vectors} {rs : List Receipt}
    (state : Reused old v rs) (a : Allocated old b) (view : Mirrors m v b)
    (fits : ∀ c, c < 8 → rs.length ≤ (old c).cap) (small : rs.length ≤ 65535) :
    Backing m b (shape rs.length) (rs.map project) := by
  have ref := backed state fits a small m
  refine ⟨ref.size,ref.fits,ref.aligned,?_⟩
  intro k r found c hc i hi
  have len := (List.getElem?_eq_some_iff.mp found).choose
  rw [List.length_map] at len
  have span := Nat.mul_le_mul_right (stride (wide c)) len
  rw [Nat.succ_mul] at span
  have cap := Nat.mul_le_mul_right (stride (wide c)) (fits c hc)
  have bound := a.fits c hc
  simp only [Region.stop,allocation] at bound
  let q := BitVec.ofNat 64 ((b c).toNat + k * stride (wide c) + i)
  have addr : q.toNat = (b c).toNat + k * stride (wide c) + i := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have hit : (allocation v b c).contains q := by
    simp only [Region.contains,Region.stop,allocation,state.capacity c hc,addr]
    omega
  rw [view c hc q hit,addr,show (b c).toNat + k * stride (wide c) + i - (b c).toNat =
    k * stride (wide c) + i by omega, state.live c hc _ (by omega)]
  exact (directPacked rs c hc).bytes k r found i hi

#print axioms painted
#print axioms untouched
#print axioms exposed
end NiuePay.A64.Deferred.Capture.Projection.Pusher
