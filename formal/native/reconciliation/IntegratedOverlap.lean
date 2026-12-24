import IntegratedFinal

/-! Exact copy contents even with destructive overlapping CPYF, wrapping
    64-bit addresses, or a direction chosen from wrapped 56-bit slices. -/
namespace NiuePay.IntegratedOverlap
open IntegratedMemory IntegratedCursor IntegratedStage IntegratedStart IntegratedStore
     IntegratedStream IntegratedAddresses IntegratedFootprint IntegratedFinal
set_option autoImplicit false
set_option maxHeartbeats 8000000

def offset (p : Plan) (n i : Nat) := if backwards p then n - 1 - i else i

def gap (p : Plan) (s : Span) :=
  (if backwards p then s.src - s.dst else s.dst - s.src).toNat

def period (p : Plan) (s : Span) := if gap p s = 0 then 2^64 else gap p s

theorem positive (p : Plan) (s : Span) : 0 < period p s := by
  unfold period
  split <;> omega

theorem unitStride (p : Plan) (cp : copy p.kind = true) : stride p = 1 := by
  cases k : p.kind <;> simp [k,copy,stride] at cp ⊢

theorem period_after (p : Plan) (s : Span) (cp : copy p.kind = true) :
    period p (after p s) = period p s := by
  have diff (x y z : Addr) : x + z - (y + z) = x - y := by
    rw [BitVec.sub_eq_iff_eq_add,← BitVec.add_assoc,BitVec.sub_add_cancel]
  cases b : backwards p <;> simp [period,gap,after,b,cp,diff]

theorem startIndex (p : Plan) (n : Nat) (cp : copy p.kind = true) :
    offset p (n+1) 0 = first p n := by simp [offset,first,unitStride p cp]

theorem move (p : Plan) (n i : Nat) (cp : copy p.kind = true) :
    offset p (n+1) (i+1) = rest p + offset p n i := by
  cases b : backwards p <;> simp [offset,rest,b,unitStride p cp] <;> omega

theorem moveSource (p : Plan) (s : Span) (n i : Nat) (cp : copy p.kind = true) :
    plus s.src (offset p (n+1) (i+1)) = plus (after p s).src (offset p n i) := by
  rw [move _ _ _ cp,(rest_point p s).2 cp,plus_add]

theorem hazard (p : Plan) (s : Span) (n j : Nat) (lt : n < 2^64)
    (hi : j ≤ n) (pos : 0 < j) :
    plus s.dst (offset p (n+1) 0) = plus s.src (offset p (n+1) j) ↔
      j = period p s := by
  have same : j = period p s ↔ j = gap p s := by
    unfold period
    split <;> omega
  have wordeq (a : Addr) : j = a.toNat ↔ word j = a := by
    rw [← BitVec.toNat_inj,word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  rw [same,gap,wordeq]
  cases way : backwards p
  · simp [offset,way,plus,BitVec.add_comm,BitVec.eq_sub_iff_add_eq,word,eq_comm]
  · simp only [offset,way,ite_true,Nat.add_sub_cancel,Nat.sub_zero,BitVec.eq_sub_iff_add_eq]
    have sum : plus s.dst n = plus (plus s.dst j) (n-j) := by
      rw [plus_add,Nat.add_sub_of_le hi]
    rw [sum,plus,plus,plus,BitVec.add_left_inj]
    rw [BitVec.add_comm s.dst (word j)]

theorem rebound (p : Plan) (c : Config) (s : Span) (n : Nat)
    (zero : s.residual = 0) (cp : copy p.kind = true) (ok : Good p s (n+1))
    (m : Image) (j : Nat) (lt : j < n) :
    (transfer p c s n m).data (plus s.src (offset p (n+1) (j%period p s + 1))) =
      m.data (plus s.src (offset p (n+1) ((j+1)%period p s))) := by
  have one := unitStride p cp
  have lt64 := ok.bound
  simp only [size,one,Nat.mul_one] at lt64
  let i := j%period p s + 1
  rw [← Nat.mod_add_mod j (period p s) 1]
  have bound : i ≤ n := by
    have := Nat.mod_le j (period p s)
    omega
  have closed : i ≤ period p s := Nat.mod_lt _ (positive p s)
  have eq := hazard p s n i (by omega) bound (by unfold i; omega)
  rcases Nat.eq_or_lt_of_le closed with yes | no
  · have e := eq.mpr yes
    have back : i % period p s = 0 := by rw [yes,Nat.mod_self]
    change (transfer p c s n m).data (plus s.src (offset p (n+1) i)) =
      m.data (plus s.src (offset p (n+1) (i%period p s)))
    rw [← e,back,startIndex _ _ cp]
    simpa only [Nat.add_zero,value,cp,ite_true] using
      written p c s n zero m 0 (stride_pos p)
  · rw [Nat.mod_eq_of_lt no]
    apply (preserved p c s n m _ _).1
    intro a ha
    rw [one] at ha
    rw [show a = 0 by omega,plus0,first_point _ _ _ zero,← startIndex _ _ cp]
    exact mt eq.mp (Nat.ne_of_lt no)

theorem periodic (p : Plan) (c : Config) (s : Span) (n : Nat)
    (zero : s.residual = 0) (cp : copy p.kind = true) (ok : Good p s n)
    (m : Image) (i : Nat) (lt : i < n) :
    (image p c n s m).data (plus s.dst (offset p n i)) =
       m.data (plus s.src (offset p n (i%period p s))) := by
  induction n generalizing s m i with
  | zero => omega
  | succ n ih =>
    rw [image]
    cases i with
    | zero =>
      have off := no_later p s n ok 0 (stride_pos p)
      rw [Nat.add_zero] at off
      rw [Nat.zero_mod,startIndex _ _ cp,(frame p c _ _ (zero_after _ _ zero) _ _ off).1]
      simpa only [Nat.add_zero,value,cp,ite_true] using
        written p c s n zero m 0 (stride_pos p)
    | succ i =>
      have rest := ih _ (zero_after _ _ zero) (continued p s n ok) (transfer p c s n m)
        i (by omega)
      rw [(rest_point p s).1,plus_add,← move p _ _ cp,period_after p s cp,
          ← moveSource _ _ _ _ cp] at rest
      exact rest.trans (rebound _ _ _ _ zero cp ok m i (by omega))

theorem allCopies (i : Input) (ok : Valid i) (m u : World) (post : Post i m u)
    (cp : copy i.kind = true) (j : Nat) (lt : j < rounds i) :
    u.mem.data (plus i.dst (offset (plan i) (rounds i) j)) =
    m.mem.data (plus i.src (offset (plan i) (rounds i) (j%period (plan i) (start i)))) := by
  rw [post.sequence]
  exact periodic _ _ _ _ rfl cp (good i ok) _ _ lt

theorem notATag (p : Plan) (c : Config) (s : Span) (n : Nat)
    (ok : Good p s n) (g : p.kind = .setg) (m : Image) (x : Addr)
    (off : ∀ j < n, plus s.dst (j*16) ≠ x) : (image p c n s m).tags x = m.tags x := by
  induction n generalizing s m with
  | zero => rfl
  | succ n ih =>
    have fwd : backwards p = false := by
      cases way : backwards p
      · rfl
      · have := ok.direction way
        rw [g] at this
        contradiction
    have ne := off 0 (by omega)
    simp only [Nat.zero_mul,plus0] at ne
    have skip : ∀ j < n, plus (after p s).dst (j*16) ≠ x := by
      intro j h
      have r : rest p = 16 := by simp [rest,fwd,stride,g]
      rw [(rest_point p s).1,plus_add,r,Nat.add_comm,← Nat.succ_mul]
      exact off _ (by omega)
    rw [image,ih _ (continued p s n ok) _ skip]
    simp [transfer,g,point,fwd,tagAt,put,Ne.symm ne]

theorem allTags (i : Input) (ok : Valid i) (m u : World) (post : Post i m u)
    (g : i.kind = .setg) (x : Addr) :
    u.mem.tags x =
      if ∃ j < rounds i, plus i.dst (j*16) = x then addressTag x else m.mem.tags x := by
  split
  · rename_i some
    obtain ⟨j,lt,rfl⟩ := some
    exact post.tags g j lt
  · rename_i none
    rw [post.sequence]
    exact notATag _ _ _ _ (good i ok) g _ _ (fun j lt h => none ⟨j,lt,h⟩)

#print axioms notATag
#print axioms allTags
#print axioms rebound
#print axioms periodic
#print axioms allCopies
#print axioms positive
#print axioms unitStride
#print axioms period_after
#print axioms startIndex
#print axioms move
#print axioms moveSource
#print axioms hazard
end NiuePay.IntegratedOverlap
