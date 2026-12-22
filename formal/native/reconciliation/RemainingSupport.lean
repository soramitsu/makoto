import RemainingExtension

/-! The only inputs to the three write histories are opcode slices.
Use field equality to replay the prior representative-word checks on
an arbitrary decoder frame, even when the other observations differ. -/
namespace NiuePay.RemainingSupport
open ExecutionOperands ExecutionWrites
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
noncomputable section

abbrev Fields := List (Nat × Nat)

def uses (offsets : Fields) : Expr → Bool
  | .num _ => true
  | .field f => offsets.contains (f.low,f.width)
  | .bin _ x y | .join _ x y => uses offsets x && uses offsets y
  | .slice _ _ _ x => uses offsets x
  | _ => false

def same (offsets : Fields) (s t : Frame) :=
  ∀ f : Field, (f.low,f.width) ∈ offsets →
    (slice f s.word).toNat = (slice f t.word).toNat

theorem eval_eq {k : Fields} {s t : Frame} (fields : same k s t)
    (x : Expr) (ok : uses k x = true) : eval s false x = eval t false x := by
  induction x with
  | num => rfl
  | field f =>
    have member : (f.low,f.width) ∈ k := by simpa [uses,List.contains_iff_mem] using ok
    simp [eval,fields f member]
  | slice _ _ _ x ih =>
    change uses k x = true at ok
    simp [eval,ih ok]
  | bin _ _ _ left right | join _ _ _ left right =>
    simp only [uses,Bool.and_eq_true] at ok
    simp [eval,left ok.1,right ok.2]
  | signed | extend | ite | oracle => contradiction

def supported (k : Fields) (w : Write) := uses k w.active && uses k w.value

theorem winner_eq {k : Fields} {s t : Frame} (fields : same k s t)
    (ws : List Write) (i : Nat) (ok : ws.all (supported k) = true) :
    winner s ws i = winner t ws i := by
  induction ws generalizing i with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons,supported,Bool.and_eq_true] at ok
    rw [winner,winner,ih _ ok.2,eval_eq fields _ ok.1.1,eval_eq fields _ ok.1.2]

theorem trace_eq {k : Fields} {s t : Frame} (fields : same k s t)
    (u : Trace) (ungated : u.gated = false) (integer : u.kind = .integer)
    (usesK : u.events.all (supported k) = true) :
    observe s false u = observe t false u := by
  simp [observe,ungated,integer,winner_eq fields _ 0 usesK,result]

def segmentFields : Fields := [(16,4),(20,1)]
def turnFields : Fields := [(22,2),(19,2),(16,3)]

def segKey (word : Nat) := word / 65536 % 32
def rotKey (word : Nat) := (word / 4194304 % 4) * 32 + segKey word
def rotWord (n : Nat) := n/32 * 2^22 + n%32 * 2^16

def rep (word : Nat) : Frame := ⟨word,false,fun _ _ => 0⟩

theorem seg_same (s : Frame) :
    same segmentFields s (rep (segKey s.word * 2^16)) := by
  rintro ⟨l,w,h,k⟩ m
  simp only [segmentFields,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at m
  rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · change s.word / 65536 % 16 = (s.word / 65536 % 32 * 65536) / 65536 % 16
    omega
  · change s.word / 1048576 % 2 = (s.word / 65536 % 32 * 65536) / 1048576 % 2
    omega

theorem canonical (x : Nat) :
    rotWord (rotKey x) = x / 4194304 % 4 * 4194304 + x / 65536 % 32 * 65536 := by
  unfold rotWord rotKey segKey
  change _ * 4194304 + _ * 65536 = _
  omega

def middle (x : Nat) := (x / 64 % 4)*64+x%32

theorem middle_values (x : Nat) :
    x / 64 % 4 = middle x / 64 % 4 ∧ x / 8 % 4 = middle x / 8 % 4 ∧
    x % 8 = middle x % 8 := by
  unfold middle
  omega

theorem rot_same (s : Frame) :
    same turnFields s (rep (rotWord (rotKey s.word))) := by
  let x := s.word / 65536
  have hx : s.word / 4194304 = x / 64 := by
    unfold x; rw [Nat.div_div_eq_div_mul]
  have hy : s.word / 524288 = x / 8 := by
    unfold x; rw [Nat.div_div_eq_div_mul]
  have he : rotWord (rotKey s.word) = middle x * 65536 := by
    rw [canonical,hx,middle,Nat.add_mul,Nat.mul_assoc]
  rw [he]
  have lower : middle x * 65536 / 65536 = middle x := Nat.mul_div_cancel _ (by decide)
  have high : middle x * 65536 / 4194304 = middle x / 64 :=
    (Nat.div_div_eq_div_mul (middle x*65536) 65536 64).symm.trans (by rw [lower])
  have mid : middle x * 65536 / 524288 = middle x / 8 :=
    (Nat.div_div_eq_div_mul (middle x*65536) 65536 8).symm.trans (by rw [lower])
  obtain ⟨a,b,c⟩ := middle_values x
  rintro ⟨l,w,h,k⟩ m
  simp only [turnFields,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at m
  rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · change s.word / 4194304 % 4 = middle x * 65536 / 4194304 % 4
    rw [hx,high,a]
  · change s.word / 524288 % 4 = middle x * 65536 / 524288 % 4
    rw [hy,mid,b]
  · change x % 8 = middle x * 65536 / 65536 % 8
    rw [lower,c]

theorem segment (s : Frame) :
    ∃ i j x y, observe s false t7 = some (i,.number x) ∧
      observe s false t8 = some (j,.number y) ∧ x.toNat ∈ InnerEffects.sizes ∧
      y.toNat < 128 / x.toNat := by
  have h := RemainingSelectors.duplicate (segKey s.word) (Nat.mod_lt _ (by decide))
  rw [trace_eq (seg_same s) t7 rfl rfl (by decide +kernel),
      trace_eq (seg_same s) t8 rfl rfl (by decide +kernel)]
  unfold RemainingSelectors.segment at h
  change (match observe (rep (segKey s.word * 2^16)) false t7,
                observe (rep (segKey s.word * 2^16)) false t8 with
          | some (i,.number size), some (j,.number index) =>
            i == j && InnerEffects.sizes.contains size.toNat &&
            decide (0 ≤ index ∧ index.toNat < 128 / size.toNat)
          | _, _ => false) = true at h
  split at h
  · rename_i i x j y hx hy
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem] at h
    exact ⟨i,j,x,y,hx,hy,h.1.2,h.2.2⟩
  · contradiction

#print axioms eval_eq
#print axioms winner_eq
#print axioms trace_eq
#print axioms seg_same
#print axioms canonical
#print axioms middle_values
#print axioms rot_same
#print axioms segment
end
end NiuePay.RemainingSupport
