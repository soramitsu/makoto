import BridgeProgram

/-!
Ownership is determined by capacity, independently of the current length
and the contents of the inactive tail. A zero-capacity vector need not
have a unique data address. Only actual allocations enter the trace.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Lifetime
open NiuePay.Batch ColumnMemory DescriptorMemory
set_option maxRecDepth 12288
set_option maxHeartbeats 1600000
set_option format.width 200

def owners (v : Vectors) (b : Bases) (cs : List Nat) : List Word :=
  (cs.filter (fun c => decide ((v c).cap ≠ 0))).map b

def owned (v : Vectors) (b : Bases) := owners v b (List.range 8)

variable {v w : Vectors} {b : Bases} {c d : Nat}

theorem owner (p : Word) :
    p ∈ owned v b ↔ ∃ i, i < 8 ∧ (v i).cap ≠ 0 ∧ b i = p := by
  simp [owned,owners,and_assoc]

theorem step (v : Vectors) (b : Bases) (c : Nat) (cs : List Nat) :
    owners v b (c::cs) =
      if (v c).cap = 0 then owners v b cs else b c :: owners v b cs := by
  by_cases eq : (v c).cap = 0 <;> simp [owners,eq]

theorem stable (cap : ∀ i, i < 8 → (w i).cap = (v i).cap) (b : Bases) :
    owned w b = owned v b := by
  unfold owned owners
  congr 1
  apply List.filter_congr
  intro i hi
  rw [cap i (List.mem_range.mp hi)]

theorem full (room : ∀ i, i < 8 → 0 < (v i).cap) (b : Bases) :
    owned v b = (List.range 8).map b := by
  unfold owned owners
  rw [List.filter_eq_self.mpr]
  exact fun i hi => decide_eq_true (Nat.ne_of_gt (room i (List.mem_range.mp hi)))

theorem capacity (a : Allocated v b) (hc : c < 8) :
    (BitVec.ofNat 64 (v c).cap).toNat = (v c).cap := by
  have fit : (b c).toNat + (v c).cap * stride (wide c) < 2^64 := a.fits c hc
  apply Boundary.fits
  unfold stride at fit
  split at fit <;> omega

private theorem positive (v : Vectors) (b : Bases) (hc : (v c).cap ≠ 0) :
    (b c).toNat < (allocation v b c).stop := by
  change _ < (b c).toNat + (v c).cap * stride (wide c)
  unfold stride
  split <;> omega

theorem distinct (a : Allocated v b) (hc : c < 8) (hd : d < 8)
    (left : (v c).cap ≠ 0) (right : (v d).cap ≠ 0) (ne : c ≠ d) : b c ≠ b d := by
  have first := positive v b left
  have last := positive v b right
  have sep : (allocation v b c).stop ≤ (b d).toNat ∨
    (allocation v b d).stop ≤ (b c).toNat := a.apart c hc d hd ne
  intro eq
  rw [eq] at first sep
  omega

theorem unique (a : Allocated v b) : (owned v b).Nodup := by
  unfold owned owners List.Nodup
  rw [List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ (List.nodup_range.filter _)
  intro c d left right ne
  simp only [List.mem_filter,List.mem_range,decide_eq_true_eq] at left right
  exact distinct a left.1 right.1 left.2 right.2 ne

/-- Refuse a skipped, duplicated, reordered or unexpected address. -/
def consume : List Word → List Word → Option (List Word)
  | live, [] => some live
  | [], _::_ => none
  | p::ps, q::qs => if p = q then consume ps qs else none

theorem exhausted (live trace : List Word) :
    consume live trace = some [] ↔ trace = live := by
  induction trace generalizing live with
  | nil => simp [consume,eq_comm]
  | cons q qs ih =>
    cases live with
    | nil => simp [consume]
    | cons p ps =>
      by_cases eq : p = q
      · subst p; simp [consume,ih]
      · simp [consume,eq,Ne.symm eq]

#print axioms owner
#print axioms step
#print axioms stable
#print axioms full
#print axioms capacity
#print axioms distinct
#print axioms unique
#print axioms exhausted
end NiuePay.A64.Deferred.Capture.Projection.Lifetime
