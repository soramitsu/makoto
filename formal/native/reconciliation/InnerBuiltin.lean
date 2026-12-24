import InnerGuarded
namespace NiuePay.InnerBuiltin
open OperandSites OperandMachine OperandEntry InnerPlain ExecutionHelpers
open ExecutionOperands (Field Pieces slice)
open OperandClosure (normal)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
noncomputable section

inductive Mode where
  | direct | it | sve | fp | no15 | vmov
  deriving DecidableEq

def bits (low width word : Nat) := (BitVec.ofNat width (word/2^low)).toNat

def requires (r : Registers) : Mode → Prop
  | .direct => True
  | .it => (r.aarch32 || supports false r.features) = true
  | .sve => bits 22 2 r.word.toNat ≠ 0
  | .fp => bits 22 2 r.word.toNat ≠ 2
  | .no15 => bits 8 4 r.word.toNat ≠ 15
  | .vmov => bits 5 1 r.word.toNat = 1 → bits 8 4 r.word.toNat ≠ 15

def field (lo w : Nat) : Input → Bool
  | .assembled (.field f) _ => f.low == lo && f.width == w
  | _ => false

def zero : Input → Bool
  | .assembled (.literal _ n _) _ => n == 0
  | _ => false

theorem field_read (p : Input) (word lo w : Nat) (h : field lo w p = true) :
    input false word p = bits lo w word := by
  unfold field at h
  split at h
  · rename_i f _
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    rw [← h.1,← h.2]
    rfl
  · contradiction

theorem zero_read (p : Input) (word : Nat) (h : zero p = true) : input false word p = 0 := by
  unfold zero at h
  split at h
  · simp only [beq_iff_eq] at h
    subst_vars
    simp [input,Pieces.read,Pieces.width]
  · contradiction

def accepted (v : Mode) : Rule → Bool
  | .vector fixed f _ => field 22 2 f && decide (v = (if fixed then .fp else .sve))
  | .simd o m _ => field 8 4 m && (zero o || decide (v = .no15) ||
      (field 5 1 o && decide (v = .vmov)))
  | _ => true

theorem goodTable (c : Bool) (k : Fin 32) :
    (if c then fromSail.thumb else fromSail.arm)[k.val]?.any (fun p => !p.isEmpty) = true := by
  revert c k; decide +kernel

theorem goodSIMD (a b : Bool) (k : Fin 31) :
    (fromSail.simd a b)[k.val]?.any (fun p => p.any (fun x => !x.isEmpty)) = true := by
  revert a b k; decide +kernel

theorem immediate (c : Bool) (x : Nat) (k : Fin 32) :
    normal (value false x (if c then fromSail.thumb else fromSail.arm) k.val) := by
  have h := goodTable c k
  unfold value
  split <;> rename_i eq <;> simp [eq,normal] at *

theorem vector (x : Nat) (fixed : Bool) (k : Fin 4)
    (ok : k.val ≠ if fixed then 2 else 0) :
    normal (floating false fixed x k.val fromSail.vector) := by
  have tab : ∀ b : Bool, ∀ i : Fin 4, i.val ≠ (if b then 2 else 0) →
      (if b then (i.val == 0 || i.val == 1 || i.val == 3) else i.val != 0) = true := by decide
  have h := tab fixed k ok
  have zero : normal (value false x fromSail.vector 0) := trivial
  have one : normal (value false x fromSail.vector 1) := trivial
  have two : normal (value false x fromSail.vector 2) := trivial
  have cases4 : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 := by omega
  cases fixed <;> rcases cases4 with eq|eq|eq|eq <;>
    simp [eq] at h <;> rw [eq] <;> trivial

theorem simd (a b : Bool) (x : Nat) (k : Fin 31) :
    normal (expand false x (fromSail.simd a b) k.val) := by
  have h := goodSIMD a b k
  unfold expand
  split <;> rename_i eq <;> simp [eq,normal] at *

theorem named (t : Tag) (n : Nat) : normal (constructor fromSail t n) := by
  unfold constructor
  split <;> trivial

theorem ready (v : Mode) (r : Registers) (h : requires r v)
    (rule : Rule) (ok : valid fromSail rule = true) (allow : accepted v rule = true) :
    normal (run false fromSail (context sail false r).state emittedChoice rule) := by
  cases rule with
  | lookup => apply named
  | current => apply named
  | immediate thumb p =>
    have n := bounds r.word.toNat p
    simp only [valid,Bool.and_eq_true,beq_iff_eq] at ok
    rw [ok.1] at n
    exact immediate thumb _ ⟨input false r.word.toNat p / 128,by omega⟩
  | vector fixed f x =>
    simp only [accepted,Bool.and_eq_true,decide_eq_true_eq] at allow
    have n := bounds r.word.toNat f
    simp only [valid,Bool.and_eq_true,beq_iff_eq] at ok
    rw [ok.1.1] at n
    have eq := field_read f r.word.toNat _ _ allow.1
    refine vector _ fixed ⟨input false r.word.toNat f,n⟩ ?_
    simp only [eq]
    rw [allow.2] at h
    cases fixed <;> exact h
  | simd o m x =>
    have a := bounds r.word.toNat o
    have b := bounds r.word.toNat m
    simp only [valid,Bool.and_eq_true,beq_iff_eq] at ok
    rw [ok.1.1.1.1.1.1] at a
    rw [ok.1.1.1.1.1.2] at b
    simp only [accepted,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at allow
    have main := field_read m r.word.toNat 8 4 allow.1
    refine simd _ _ _ ⟨input false r.word.toNat o * 16 + input false r.word.toNat m,?_⟩
    rcases allow.2 with (z|rfl)|⟨slot,rfl⟩
    · have := zero_read o r.word.toNat z
      omega
    · change bits 8 4 r.word.toNat ≠ 15 at h
      omega
    · have := field_read o r.word.toNat _ _ slot
      change bits 5 1 r.word.toNat = 1 → bits 8 4 r.word.toNat ≠ 15 at h
      omega
  | byte | carry | unknownInt | unknownShift => trivial

#print axioms field_read
#print axioms zero_read
#print axioms goodTable
#print axioms goodSIMD
#print axioms immediate
#print axioms vector
#print axioms simd
#print axioms named
#print axioms ready
end
end NiuePay.InnerBuiltin
