import IntegratedMemory
import EffectMopsChoice

/-! Relate the word-level MOPS loop heads to a logical interval. A
    signed forward cursor uses a negative distance from a fixed end.
    A signed reverse cursor uses the remaining length from the base.
    Unsigned modes keep moving pointers. -/
namespace NiuePay.IntegratedCursor
open IntegratedMemory
set_option autoImplicit false
set_option maxHeartbeats 8000000

abbrev Addr := BitVec 64
def word (n : Nat) : Addr := BitVec.ofNat 64 n

structure Plan where
  kind : Kind
  mode : Mode
  deriving DecidableEq, Repr

def stride (p : Plan) : Nat := if decide (p.kind = .setg) then 16 else 1

def signed (p : Plan) := decide (p.mode = .signedForward) || decide (p.mode = .signedReverse)

def backwards (p : Plan) := decide (p.mode = .signedReverse) || decide (p.mode = .unsignedReverse)

def live (p : Plan) (remaining : Addr) : Bool :=
  if signed p then
    if copy p.kind then decide (remaining.toInt ≠ 0) else decide (remaining.toInt < 0)
  else decide (remaining.toNat > 0)

/-- The signed CPY branch tests the full residual count. -/
def reverseAt (p : Plan) (total : Addr) : Bool :=
  if decide (p.kind = .cpy) then
    if signed p then !(decide (total.toInt < 0)) else decide (p.mode = .unsignedReverse)
  else false

structure Head where
  dst : Addr
  src : Addr
  total : Addr
  remaining : Addr
  deriving DecidableEq, Repr

def location (p : Plan) (h : Head) (a : Addr) (b : Nat) :=
  if signed p then
    a + (if reverseAt p h.total then h.total - word b else h.total)
  else if reverseAt p h.total then a - word b else a

def advance (p : Plan) (h : Head) (b : Nat) : Head :=
  let inc := reverseAt p h.total
  let count := fun n => if signed p && !inc then n + word b else n - word b
  let ptr := fun a => if signed p then a else if inc then a - word b else a + word b
  ⟨ptr h.dst, if copy p.kind then ptr h.src else h.src, count h.total, count h.remaining⟩

/-- The residual bytes remain for the next stage. The two base pointers
    name the low ends of the unconsumed range even for reverse copies. -/
structure Span where
  dst : Addr
  src : Addr
  residual : Nat
  deriving DecidableEq, Repr

def size (p : Plan) (s : Span) (n : Nat) := s.residual + n * stride p

def after (p : Plan) (s : Span) : Span :=
  if backwards p then s else
    ⟨s.dst + word (stride p), if copy p.kind then s.src + word (stride p) else s.src, s.residual⟩

def encode (p : Plan) (s : Span) (n : Nat) : Head :=
  let atEnd := decide (p.mode = .signedForward) || decide (p.mode = .unsignedReverse)
  let len := word (size p s n)
  let offset := fun a => if atEnd then a + len else a
  let count := fun x => if decide (p.mode = .signedForward) then -x else x
  ⟨offset s.dst, if copy p.kind then offset s.src else s.src,
   count len, count (word (n*stride p))⟩

def point (p : Plan) (s : Span) (n : Nat) (a : Addr) :=
  if backwards p then a + word (size p s n) else a

structure Good (p : Plan) (s : Span) (n : Nat) : Prop where
  direction : backwards p = true → p.kind = .cpy
  bound : size p s n < 2^63
  alignment : p.kind = .setg → s.residual % 16 = 0 ∧ (0 < n → s.dst.toNat % 16 = 0)

theorem stride_pos (p : Plan) : 0 < stride p := by unfold stride; split <;> decide

theorem oneMore (p : Plan) (s : Span) (n : Nat) :
    size p s (n+1) = size p s n + stride p := by
  simp [size,Nat.add_mul,Nat.add_assoc]

theorem after_size (p : Plan) (s : Span) (n : Nat) : size p (after p s) n = size p s n := by
  unfold after
  split <;> rfl

theorem continued (p : Plan) (s : Span) (n : Nat) (ok : Good p s (n+1)) :
    Good p (after p s) n := by
  refine ⟨ok.direction,?_,?_⟩
  · rw [after_size]
    have bound := ok.bound
    rw [oneMore] at bound
    omega
  · intro g
    have ⟨al,ha⟩ := ok.alignment g
    have d := ha (by omega)
    unfold after
    split
    · exact ⟨al,fun _ => d⟩
    · refine ⟨al,fun _ => ?_⟩
      simp only [BitVec.toNat_add,stride,g,decide_true,↓reduceIte,word,BitVec.toNat_ofNat]
      omega

theorem unpack (n : Nat) (fit : n < 2^63) :
    (word n).toNat = n ∧ (word n).toInt = ↑n ∧ (-word n).toInt = -↑n := by
  constructor
  · rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  · have h (x : Int) (a : -2^63 ≤ x) (b : x < 2^63) :=
      BitVec.toInt_ofInt_eq_self (w:=64) (n:=x) (by decide) a b
    have neg := h (-↑n) (by omega) (by omega)
    have pos := h ↑n (by omega) (by omega)
    rw [BitVec.ofInt_neg,BitVec.ofInt_natCast] at neg
    rw [BitVec.ofInt_natCast] at pos
    exact ⟨pos,neg⟩

theorem ready (p : Plan) (s : Span) (n : Nat) (ok : Good p s (n+1)) :
    live p (encode p s (n+1)).remaining = true ∧
    reverseAt p (encode p s (n+1)).total = backwards p := by
  have f := stride_pos p
  have k := ok.bound
  have pos : 0 < (n+1) * stride p := Nat.mul_pos (by omega) f
  have ht := unpack _ k
  have hs := unpack ((n+1)*stride p) (by unfold size at k; omega)
  have total : 0 < size p s (n+1) := by unfold size; omega
  have way := ok.direction
  unfold encode
  generalize (n+1)*stride p = rem at pos hs ⊢
  cases hm : p.mode <;> simp [hm,backwards] at way <;>
    simp [live,signed,reverseAt,backwards,hm,ht.2.1,ht.2.2,hs.1,hs.2.1,hs.2.2,pos,total]
  · exact Or.inr (by omega)
  all_goals simp_all [copy] <;> omega

theorem done (p : Plan) (s : Span) : live p (encode p s 0).remaining = false := by
  have z : word 0 = 0 := rfl
  simp [encode,live,z]

theorem amount (p : Plan) (s : Span) (n : Nat) (ok : Good p s (n+1)) :
    let h := encode p s (n+1)
    if signed p then
      if reverseAt p h.total then ↑(stride p) ≤ h.remaining.toInt
      else ↑(stride p) ≤ -h.remaining.toInt
    else stride p ≤ h.remaining.toNat := by
  simp only [(ready p s n ok).2]
  have k := ok.bound
  have pos : stride p ≤ (n+1) * stride p := by rw [Nat.succ_mul]; omega
  have hs := unpack ((n+1)*stride p) (by unfold size at k; omega)
  unfold encode
  generalize (n+1)*stride p = rem at pos hs ⊢
  cases hm : p.mode <;>
    simp [signed,backwards,hm,hs.1,hs.2.1,hs.2.2,pos]

theorem add_swap (a b c : Addr) : a + b + c = a + c + b := by
  rw [BitVec.add_assoc,BitVec.add_comm b c,← BitVec.add_assoc]

theorem step (p : Plan) (s : Span) (n : Nat) (ok : Good p s (n+1)) :
    advance p (encode p s (n+1)) (stride p) = encode p (after p s) n := by
  simp only [advance,(ready p s n ok).2]
  simp only [encode,after_size,oneMore, Nat.succ_mul,
             word,BitVec.ofNat_add]
  cases hm : p.mode <;> cases hc : copy p.kind <;>
    simp [after,signed,backwards,hm,hc,word,BitVec.neg_add,BitVec.sub_add_cancel,
      BitVec.add_sub_cancel,← BitVec.add_assoc,add_swap]

theorem subtail (a b c : Addr) : a + (b + c) - c = a + b := by
  rw [← BitVec.add_assoc,BitVec.add_sub_cancel]

theorem target (p : Plan) (s : Span) (n : Nat) (ok : Good p s (n+1)) :
    location p (encode p s (n+1)) (encode p s (n+1)).dst (stride p)
      = point p s n s.dst ∧
    (copy p.kind = true →
      location p (encode p s (n+1)) (encode p s (n+1)).src (stride p)
        = point p s n s.src) := by
  simp only [location,(ready p s n ok).2]
  simp only [encode,oneMore,word,BitVec.ofNat_add]
  cases hm : p.mode <;>
    simp +contextual [point,signed,backwards,hm,word,BitVec.add_sub_cancel,BitVec.add_neg_eq_sub,subtail]

#print axioms done
#print axioms amount
#print axioms step
#print axioms target
#print axioms continued
#print axioms unpack
#print axioms ready
end NiuePay.IntegratedCursor
