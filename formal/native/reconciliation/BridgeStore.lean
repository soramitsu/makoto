import PushBatch

/-!
Use one address space for the ledger, vector headers and payload.
A later length, capacity or data-pointer load sees every preceding
write. On the reserved path disjointness permits moving the length
writes after the payload stores for comparison with the split model.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Bridge
open NiuePay.Batch ColumnMemory Pusher
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000
set_option format.width 200

def store (p : Word) (r : Row) : Nat → Nat → Memory → Option Memory
  | 0, _, m => some m
  | n+1, c, m => do
    let i ← read64 m (offset p (24*c + 16))
    let cap ← read64 m (offset p (24*c))
    if i = cap then none
    else
      let ptr ← read64 m (offset p (24*c + 8))
      let data := putBytes m (address ptr i (wide c)) r c
      store p r n (c+1) (write64 data (offset p (24*c + 16)) (i+1))

abbrev heads := ClosureMemory.vectorArea

def Disjoint (p : Word) (v : Vectors) (b : Bases) : Prop :=
  ∀ c, c < 8 → (allocation v b c).separate (heads p)

def combined (p : Word) (m : Memory) (v : Vectors) (b : Bases) (r : Row) (n : Nat) :=
  writePrefix (paint m v b r n) p (increment v) n

variable {p q : Word} {v : Vectors} {b : Bases} {m : Memory} {c : Nat}

theorem kept {post : Memory} (h : LiveHeaders m p v b)
    (same : ∀ t, (heads p).contains t → post t = m t) :
    LiveHeaders post p v b := by
  have fit := h.fit
  have eq (i : Nat) (hi : i < 192) : post (offset p i) = m (offset p i) := by
    apply same
    change p.toNat ≤ (offset p i).toNat ∧ (offset p i).toNat < p.toNat + 192
    rw [position (by omega)]
    omega
  refine ⟨fit,h.aligned,?_,?_,?_⟩
  · intro j hj i hi
    exact (eq _ (by omega)).trans (h.capacities j hj i hi)
  · intro j hj i hi
    exact (eq _ (by omega)).trans (h.data j hj i hi)
  · intro j hj i hi
    exact (eq _ (by omega)).trans (h.sizes j hj i hi)

private theorem enclosed (a : Allocated v b) (ok : spare v = true) (r : Row) (hc : c < 8)
    (hit : (Region.mk (Pusher.target v b c) (stride (wide c))).contains q) :
    (allocation v b c).contains q := by
  have span := Nat.mul_le_mul_right (stride (wide c)) ((spareEq v).mp ok c hc)
  rw [Nat.succ_mul] at span
  simp only [Region.contains,Region.stop,allocation,(safe a ok r c hc).start] at hit ⊢
  omega

private theorem untouchedHeaders (h : LiveHeaders m p v b) (a : Allocated v b)
    (sep : Disjoint p v b) (ok : spare v = true) (r : Row) (n : Nat) (hn : n ≤ 8) :
    LiveHeaders (paint m v b r n) p v b := by
  apply kept h
  intro t atHead
  apply Pusher.untouched
  intro j hj hit
  exact away (sep j (by omega)) (enclosed a ok r (by omega) hit) atHead

-- The exact values of the two writes are immaterial. Only their
-- byte ranges justify interchanging them.
private theorem commute (fit : p.toNat + 192 ≤ 2^64) (a : Allocated v b)
    (sep : Disjoint p v b) (ok : spare v = true) (r : Row) (hc : c < 8)
    (n : Nat) (hn : n ≤ 8) :
    putBytes (writePrefix m p (increment v) n) (Pusher.target v b c) r c =
      writePrefix (putBytes m (Pusher.target v b c) r c) p (increment v) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [writePrefix,writePrefix,← ih (by omega)]
    funext t
    by_cases hit : (Region.mk (Pusher.target v b c) (stride (wide c))).contains t
    · have miss := away (sep c hc) (enclosed a ok r hc hit)
      change ¬(p.toNat ≤ t.toNat ∧ t.toNat < p.toNat + 192) at miss
      have skip : ¬((offset p (24*n+16)).toNat ≤ t.toNat ∧
          t.toNat < (offset p (24*n+16)).toNat + 8) := by
        rw [position (by omega)]
        omega
      simp only [write64,putBytes,if_neg skip,if_pos hit]
    · simp only [putBytes,write64,if_neg hit]

theorem sequential (h : LiveHeaders m p v b) (a : Allocated v b)
    (sep : Disjoint p v b) (ok : spare v = true) (r : Row) (fuel c : Nat) (len : c+fuel = 8) :
    store p r fuel c (combined p m v b r c) = some (combined p m v b r 8) := by
  induction fuel generalizing c with
  | zero =>
    have : c = 8 := by omega
    subst c
    rfl
  | succ n ih =>
    have hc : c < 8 := by omega
    have h' := untouchedHeaders h a sep ok r c (by omega)
    obtain ⟨i,cap,ptr⟩ := before h' (increment v) c hc
    rw [store]
    simp only [combined,i,cap,ptr,Option.bind_eq_bind,Option.bind_some,if_neg (safe a ok r c hc).guard]
    have step := ih (c+1) (by omega)
    simp only [combined,paint,writePrefix] at step
    rw [show address (b c) (BitVec.ofNat 64 (v c).len) (wide c) = Pusher.target v b c from rfl,
        commute h.fit a sep ok r hc _ (by omega)]
    exact step

theorem outside (h : LiveHeaders m p v b) (a : Allocated v b) (ok : spare v = true)
    (r : Row) (miss : ¬(heads p).contains q) (other : ∀ j, j < 8 → ¬(allocation v b j).contains q) :
    combined p m v b r 8 q = m q := by
  refine (Pusher.outside h.fit (increment v) q miss).trans ?_
  apply Pusher.untouched
  intro j hj hit
  exact other j hj (enclosed a ok r hj hit)

theorem stored (h : LiveHeaders m p v b) (a : Allocated v b)
    (src : Mirrors m v b) (sep : Disjoint p v b) (ok : spare v = true) (r : Row) :
    let post := combined p m v b r 8
    LiveHeaders post p (append stores v r) b ∧ Mirrors post (append stores v r) b := by
  refine ⟨Pusher.headers (untouchedHeaders h a sep ok r 8 (by decide)) a ok r,?_⟩
  intro j hj t hit
  have eq : allocation (append stores v r) b j = allocation v b j := by
    rw [allocation,(safe a ok r j hj).stable]; rfl
  have miss := away (sep j hj) (eq ▸ hit : (allocation v b j).contains t)
  exact (Pusher.outside h.fit (increment v) t miss).trans (painted a ok src r j hj t hit)

#print axioms kept
#print axioms sequential
#print axioms outside
#print axioms stored
end NiuePay.A64.Deferred.Capture.Projection.Bridge
