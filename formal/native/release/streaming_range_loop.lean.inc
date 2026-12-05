namespace Norito.Release.StreamingRange
open Makoto.Crc64 Makoto.Crc64Fold

def consume (m : Mem) : Nat → Nat → Word → Word
  | 0,_,crc => crc
  | n+1,p,crc => consume m n (p+1) (bitFinal crc (m.byte p))

def bytes (m : Mem) : Nat → Nat → List Byte
  | 0,_ => []
  | n+1,p => m.byte p :: bytes m n (p+1)

theorem consumeCorrect (m : Mem) (n p : Nat) (seed : Word) :
    consume m n p seed = ~~~((bytes m n p).foldl byteUpdate (~~~seed)) := by
  induction n generalizing p seed with
  | zero => simp [consume,bytes]
  | succ n ih => simp only [consume,bytes,List.foldl_cons,ih,bitFinal,BitVec.not_not]

theorem consumeJoin (m : Mem) (n k p : Nat) (seed : Word) :
    consume m (n+k) p seed = consume m k (p+n) (consume m n p seed) := by
  induction n generalizing p seed with
  | zero => simp [consume]
  | succ n ih => rw [Nat.succ_add]; simp only [consume]; rw [ih]; congr 1 <;> omega

def afterTrip (m : Mem) (s : Cpu) := let t := pass m s; put t 9 (t.x 9-1)

-- Branch flags come from SUBS X9,X9,#1. Every trip is the decoded nine
-- data words, this subtraction and B.NE: eleven actual instructions.
inductive Trips (m : Mem) : Cpu → Nat → Cpu → Prop where
  | last (s : Cpu) (exit : (afterTrip m s).x 9 = 0) : Trips m s 11 (afterTrip m s)
  | again {s t n} (back : (afterTrip m s).x 9 ≠ 0) (rest : Trips m (afterTrip m s) n t) : Trips m s (11+n) t

def Allowed (desc lo hi table : Nat) (r : Nat × Nat) : Prop :=
  (r.2 = 8 ∧ (r.1 = desc ∨ r.1 = desc+8)) ∨ (r.2 = 1 ∧ lo ≤ r.1 ∧ r.1 < hi) ∨
  (r.2 = 8 ∧ table ≤ r.1 ∧ r.1+8 ≤ table+128)

def Safe (desc lo hi table : Nat) (s : Cpu) := ∀ a ∈ s.reads, Allowed desc lo hi table a

private theorem safeTable (d lo hi : Nat) (table v : Word) (fits : table.toNat+128 ≤ 2^64) :
    Allowed d lo hi table.toNat (tableAddress table v,8) := by
  right; right; rw [tableAt table v fits]; have := indexBound v; exact ⟨rfl,by omega,by omega⟩

private theorem stepSafe {m s} {d lo hi : Nat} (t : Trip s (pass m s) m) (tableFit : (s.x 12).toNat+128 ≤ 2^64)
    (prev : Safe d lo hi (s.x 12).toNat s) (valid : lo ≤ (s.x 10).toNat ∧ (s.x 10).toNat < hi) :
    Safe d lo hi (s.x 12).toNat (afterTrip m s) := by
  intro a mem
  change a ∈ (pass m s).reads at mem
  rw [t.reads] at mem
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with (rfl|rfl|rfl)|old
  · exact safeTable _ _ _ _ _ tableFit
  · exact safeTable _ _ _ _ _ tableFit
  · exact Or.inr (Or.inl ⟨rfl,valid⟩)
  · exact prev a old

theorem loopCorrect (m : Mem) (d lo hi : Nat) (n : Nat) (s : Cpu)
    (count : (s.x 9).toNat = n+1) (range : lo ≤ (s.x 10).toNat ∧ (s.x 10).toNat+(n+1) = hi)
    (nonwrap : hi < 2^64) (mask : s.x 11 = 15) (mapped : TableMapped m (s.x 12).toNat)
    (fits : (s.x 12).toNat+128 ≤ 2^64) (safe : Safe d lo hi (s.x 12).toNat s) :
    ∃ t, Trips m s (11*(n+1)) t ∧ t.x 8 = consume m (n+1) (s.x 10).toNat (s.x 8) ∧
      (t.x 10).toNat = hi ∧ t.x 9 = 0 ∧ Safe d lo hi (s.x 12).toNat t := by
  induction n generalizing s
  all_goals
    have result := oneByte m s mask mapped fits
    let a := afterTrip m s
    have crc : a.x 8 = bitFinal (s.x 8) (m.byte (s.x 10).toNat) := result.crc
    have pointer : (a.x 10).toNat = (s.x 10).toNat+1 := by
      change ((pass m s).x 10).toNat = _
      rw [result.pointer,BitVec.toNat_add]; change ((s.x 10).toNat+1)%2^64 = _; omega
    have remaining : (a.x 9).toNat = (s.x 9).toNat-1 := by
      change ( ((pass m s).x 9)-1).toNat = _
      rw [result.count,BitVec.toNat_sub]; have := (s.x 9).isLt; change (2^64-1+(s.x 9).toNat)%2^64 = _; omega
    have nextSafe : Safe d lo hi (s.x 12).toNat a := stepSafe result fits safe ⟨range.1,by omega⟩
  case zero =>
      have eq : a.x 9 = 0 := BitVec.eq_of_toNat_eq (by change (a.x 9).toNat = 0; omega)
      exact ⟨a,.last _ eq,crc,by omega,eq,nextSafe⟩
  case succ n ih =>
      have nz : a.x 9 ≠ 0 := by intro e; rw [e] at remaining; simp at remaining; omega
      have ma : a.x 11 = s.x 11 := result.mask
      have ta : a.x 12 = s.x 12 := result.table
      obtain ⟨t,run,ok,ptr,zero,allowed⟩ := ih a (by omega) ⟨by omega,by omega⟩
        (ma.trans mask) (ta ▸ mapped) (ta ▸ fits) (ta ▸ nextSafe)
      refine ⟨t,?_,?_,ptr,zero,ta ▸ allowed⟩
      · rw [show 11*(n+1+1)=11+11*(n+1) by omega]; exact Trips.again nz run
      · change t.x 8 = consume m (n+1) ((s.x 10).toNat+1) (bitFinal (s.x 8) (m.byte (s.x 10).toNat)); simpa only [pointer,crc] using ok

end Norito.Release.StreamingRange
