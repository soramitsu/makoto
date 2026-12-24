import IntegratedAddresses

/-! The data and tag footprint, including modular addresses and cases of
    partial overlap. -/
namespace NiuePay.IntegratedFootprint
open IntegratedCursor IntegratedStage IntegratedMemory IntegratedStore IntegratedAddresses
set_option autoImplicit false
set_option maxHeartbeats 8000000

theorem zero_after (p : Plan) (s : Span) (zero : s.residual = 0) :
    (after p s).residual = 0 := by unfold after; split <;> exact zero

theorem first_out (p : Plan) (s : Span) (n : Nat) (zero : s.residual = 0) (x : Addr)
    (off : Outside s.dst ((n+1)*stride p) x) :
    Outside (point p s n s.dst) (stride p) x := by
  intro i hi
  rw [first_point _ _ _ zero,plus_add]
  exact off _ (first_le p n i hi)

theorem rest_out (p : Plan) (s : Span) (n : Nat) (x : Addr)
    (off : Outside s.dst ((n+1)*stride p) x) :
    Outside (after p s).dst (n*stride p) x := by
  intro i hi
  rw [(rest_point p s).1,plus_add]
  exact off _ (rest_le p n i hi)

theorem preserved (p : Plan) (c : Config) (s : Span) (n : Nat) (m : Image)
    (x : Addr) (off : Outside (point p s n s.dst) (stride p) x) :
    (transfer p c s n m).data x = m.data x ∧ (transfer p c s n m).tags x = m.tags x := by
  have h := Nat.not_lt.mpr (outside _ _ _ off)
  have ne := off 0 (stride_pos p)
  rw [plus0] at ne
  unfold transfer
  by_cases isTag : (p.kind == Kind.setg) = true <;>
    simp only [isTag,Bool.false_eq_true,ite_true,ite_false,tagAt,put,if_neg h,if_neg (Ne.symm ne),and_self]

theorem frame (p : Plan) (c : Config) (s : Span) (n : Nat) (zero : s.residual = 0)
    (m : Image) (x : Addr) (off : Outside s.dst (n*stride p) x) :
    (image p c n s m).data x = m.data x ∧ (image p c n s m).tags x = m.tags x := by
  induction n generalizing s m with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have ⟨a,b⟩ := ih _ (zero_after p s zero) (transfer p c s n m) (rest_out _ _ _ _ off)
    have ⟨d,t⟩ := preserved p c s n m x (first_out _ _ _ zero _ off)
    exact ⟨a.trans d,b.trans t⟩

theorem ordinary (p : Plan) (c : Config) (s : Span) (n : Nat) (m : Image)
    (plain : p.kind ≠ .setg) : (image p c n s m).tags = m.tags := by
  induction n generalizing s m with
  | zero => rfl
  | succ n ih =>
    simp only [image,ih]
    simp [transfer,plain,put]

theorem no_later (p : Plan) (s : Span) (n : Nat) (ok : Good p s (n+1))
    (i : Nat) (hi : i < stride p) :
    Outside (after p s).dst (n*stride p) (plus s.dst (first p n+i)) := by
  have bound := ok.bound
  unfold size at bound
  intro j hj
  rw [(rest_point p s).1,plus_add]
  have a := first_le p n i hi
  have b := rest_le p n j hj
  exact distinct _ _ _ (by omega) (by omega) (Ne.symm (disjoint p n i j hi hj))

def value (p : Plan) (c : Config) (s : Span) (m : Image) (i : Nat) :=
  if copy p.kind then m.data (plus s.src i) else c.data

theorem written (p : Plan) (c : Config) (s : Span) (n : Nat) (zero : s.residual = 0)
    (m : Image) (i : Nat) (hi : i < stride p) :
    (transfer p c s n m).data (plus s.dst (first p n+i)) =
      value p c s m (first p n+i) := by
  have f := first_point p s n zero
  have small : i < 2^64 := by unfold stride at hi; split at hi <;> omega
  have pos : (plus s.dst (first p n+i) - point p s n s.dst).toNat < stride p := by
    rw [f,← plus_add,dist _ _ small]
    exact hi
  have k : copy p.kind = true → i = 0 := by
    cases h : p.kind <;> simp [copy] <;> simp [stride,h] at hi <;> omega
  unfold transfer
  by_cases isTag : (p.kind == Kind.setg) = true <;>
    simp only [isTag,Bool.false_eq_true,ite_true,ite_false,tagAt,put,if_pos pos,value] <;>
    split
  all_goals first | rfl | rename_i h; rw [k h,Nat.add_zero,f]

theorem unconsumed (p : Plan) (c : Config) (s : Span) (n : Nat) (zero : s.residual = 0)
    (o : Ordered p s (n+1)) (m : Image) (j : Nat) (hj : j < n*stride p) :
    value p c (after p s) (transfer p c s n m) j = value p c s m (rest p+j) := by
  unfold value
  split
  · rename_i hc
    rw [(rest_point p s).2 hc,plus_add]
    apply (preserved _ _ _ _ _ _ _).1
    intro i hi
    rw [first_point _ _ _ zero,plus_add]
    exact o hc _ (first_le p n i hi) _ (rest_le p n j hj) (order p n i j hi hj)
  · rfl

theorem bytes (p : Plan) (c : Config) (s : Span) (n : Nat) (zero : s.residual = 0)
    (ok : Good p s n) (orderOK : Ordered p s n) (m : Image)
    (i : Nat) (hi : i < n*stride p) :
    (image p c n s m).data (plus s.dst i) = value p c s m i := by
  induction n generalizing s m i with
  | zero => simp at hi
  | succ n ih =>
    rw [image]
    rcases partition p n i hi with ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩
    · rw [(frame p c _ n (zero_after p s zero) _ _ (no_later p s n ok j hj)).1]
      exact written _ _ _ _ zero _ _ hj
    · have ix := ih _ (zero_after p s zero) (continued p s n ok)
        (tail_order p s n orderOK) (transfer p c s n m) j hj
      rw [(rest_point p s).1,plus_add] at ix
      exact ix.trans (unconsumed _ _ _ _ zero orderOK m _ hj)

theorem granules (p : Plan) (c : Config) (s : Span) (n : Nat) (zero : s.residual = 0)
    (ok : Good p s n) (g : p.kind = .setg) (m : Image) (i : Nat) (hi : i < n) :
    (image p c n s m).tags (plus s.dst (i*16)) = addressTag (plus s.dst (i*16)) := by
  induction n generalizing s m i with
  | zero => omega
  | succ n ih =>
    have fwd : backwards p = false := by
      cases way : backwards p
      · rfl
      · have := ok.direction way
        rw [g] at this
        contradiction
    rw [image]
    cases i with
    | zero =>
      have live := no_later p s n ok 0 (stride_pos p)
      simp only [first,fwd,Bool.false_eq_true,ite_false,Nat.add_zero] at live
      rw [Nat.zero_mul,(frame p c _ n (zero_after p s zero) _ _ live).2]
      simp [transfer,tagAt,g,point,fwd,plus0]
    | succ i =>
      have ix := ih _ (zero_after p s zero) (continued p s n ok)
        (transfer p c s n m) i (by omega)
      have r : rest p = 16 := by simp [rest,fwd,stride,g]
      rw [(rest_point p s).1,plus_add,r,Nat.add_comm,← Nat.succ_mul] at ix
      exact ix

#print axioms granules
#print axioms frame
#print axioms ordinary
#print axioms written
#print axioms unconsumed
#print axioms bytes
end NiuePay.IntegratedFootprint
