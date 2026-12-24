import InnerEffects
import ExecutionRows

/-! The count family uses ordinary operands only. Decode each component
directly from the common instruction word and the selected VL arm. -/
namespace NiuePay.InnerEffects
open ExecutionOperands ExecutionOperands.Fixed
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
noncomputable section

structure Site where
  ordinal : Nat
  decoder : String
  call : Nat
  target : String
  program : Nat
  row : Nat
  source : Op
  emitted : Op
  length : Nat
  size : Nat
  width : Nat
  control : Bool

def variableLength : Op → Bool
  | .count | .qadd | .qsub => true
  | _ => false

def legal (s : Site) : Bool :=
  decide (s.emitted = s.source) &&
  (if variableLength s.source then s.length == 0 else lengths.contains s.length) &&
  (if s.source = .pred then s.size == 0 else sizes.contains s.size) &&
  [32,64].contains s.width

def decode (s : Site) (word vl : Nat) : Arguments where
  length := vl
  size := if s.source = .pred then 8 * 2^(slice field1 word).toNat else s.size
  scalarWidth := s.width
  pattern := slice field3 word
  factor := (slice field11 word).toNat + 1
  dest := if s.source = .pred then (slice field19 word).toNat else (slice field0 word).toNat
  unsigned := s.control
  setFlags := s.control

def Selected (s : Site) (vl : Nat) :=
  if variableLength s.source then vl ∈ lengths else s.length = vl

theorem valid (s : Site) (word vl : Nat) (h : legal s = true) (sel : Selected s vl) :
    wellFormed (decode s word vl) s.source := by
  simp only [legal,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem] at h
  have a := h.1.1.2
  have b := h.1.2
  refine ⟨?_,?_,h.2,?_,?_,?_⟩
  · change vl ∈ lengths
    unfold Selected at sel
    split at sel
    · exact sel
    · next hx => rw [← sel]; simpa [hx] using a
  · by_cases p : s.source = .pred
    · have all : ∀ n : BitVec 2, 8 * 2^n.toNat ∈ sizes := by decide
      simpa only [decode,p,↓reduceIte] using all (slice field1 word)
    · simpa [decode,p] using b
  · simp [decode]
  · have lim : (slice field11 word).toNat < 16 := (slice field11 word).isLt
    exact lim
  · by_cases p : s.source = .pred
    · simp only [decode,p,↓reduceIte]
      exact (slice field19 word).isLt
    · simp only [decode,p,↓reduceIte]
      exact (slice field0 word).isLt

def lit (x : Nat) : Slot := if h : x < 2^63 then .constant x h else .other

def schema (s : Site) : List Slot :=
  let r := [a1,lit s.size,a67,a68]
  match s.source with
  | .count => r
  | .add | .sub | .zadd | .zsub => lit s.length :: r
  | .qadd | .qsub => r ++ [lit s.width,.boolVal s.control]
  | .zqadd | .zqsub => lit s.length :: r ++ [.boolVal s.control]
  | .pred => [lit s.length,a31,a2,a68,.boolVal s.control]

def parameters (op : Op) (a : Arguments) : List (Argument Unit) :=
  let r : List (Argument Unit) :=
    [.number a.dest,.number a.size,.number a.factor,.word 5 a.pattern.toNat]
  match op with
  | .count => r
  | .add | .sub | .zadd | .zsub => .number a.length :: r
  | .qadd | .qsub => r ++ [.number a.scalarWidth,.boolVal a.unsigned]
  | .zqadd | .zqsub => .number a.length :: r ++ [.boolVal a.unsigned]
  | .pred => [.number a.length,.number a.dest,.number a.size,
              .word 5 a.pattern.toNat,.boolVal a.setFlags]

theorem bounds (s : Site) (h : legal s = true) :
    s.length < 2^63 ∧ s.size < 2^63 ∧ s.width < 2^63 := by
  simp only [legal,Bool.and_eq_true,decide_eq_true_eq] at h
  have a := h.1.1.2
  have b := h.1.2
  have c := h.2
  split at a <;> split at b <;>
    simp [lengths,sizes] at a b c <;> omega

theorem source_args (s : Site) (word vl : Nat) (h : legal s = true) (sel : Selected s vl) :
    sailCall word (fun _ => ()) 0 (schema s) = parameters s.source (decode s word vl) := by
  obtain ⟨a,b,c⟩ := bounds s h
  cases op : s.source <;>
    simp [Selected,op,variableLength] at sel <;>
    simp [schema,parameters,decode,op,lit,a,b,c,a1,a31,a2,a67,a68,field3,
      sailCall,ExecutionOperands.source] <;> rw [sel]

theorem generated_args (s : Site) (word vl : Nat) (h : legal s = true) (sel : Selected s vl) :
    cCall word (fun _ => ()) 0 (schema s) = some (parameters s.source (decode s word vl)) := by
  rw [← source_args s word vl h sel]
  apply closed
  apply (noOther_iff _).mp
  obtain ⟨a,b,c⟩ := bounds s h
  cases op : s.source <;>
    simp only [schema,op,lit,a,b,c,↓reduceDIte] <;> rfl

#print axioms valid
#print axioms bounds
#print axioms source_args
#print axioms generated_args
end
end NiuePay.InnerEffects
