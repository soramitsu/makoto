/- Resolution of underspecified Constraint replies and the emitted short-circuit
   test. The two ordered lists come from separate readers. The result is one
   permitted resolution, not equivalence of sets of nondeterministic runs. -/
namespace NiuePay.IntegratedPolicy
set_option autoImplicit false

abbrev Key := Fin 79
abbrev Reply := Fin 29
abbrev Rules := List (Key × Reply)
def fallback : Reply := 0

def pick (rules : Rules) (k : Key) : Reply :=
  (rules.lookup k).getD fallback

def switchOn (k : Key) : Rules → Reply
  | [] => fallback
  | (j,c)::xs => if k == j then c else switchOn k xs

theorem switched (k : Key) (r : Rules) : switchOn k r = pick r k := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    rcases a with ⟨j,c⟩
    by_cases h : k = j
    · subst k
      simp [switchOn,pick,List.lookup]
    · have eq : (k == j) = false := by simp [h]
      simp [switchOn,pick,List.lookup,eq] at ih ⊢
      exact ih

/-- Read left to right, taking no further tests once the result is true. -/
def short (c : Reply) : List Reply → Bool
  | [] => false
  | x::xs => if c == x then true else short c xs

theorem accepted (c : Reply) (xs : List Reply) : short c xs = true ↔ c ∈ xs := by
  induction xs with
  | nil => simp [short]
  | cons x xs ih =>
    by_cases h : c = x
    · simp [short,h]
    · simp [short,h,ih]

structure Site where
  key : Key
  source : List Reply
  emitted : List Reply

def checked (rules : Rules) (s : Site) : Bool :=
  s.source == s.emitted && short (switchOn s.key rules) s.emitted

theorem guarded (rules : Rules) (sites : List Site)
    (ok : sites.all (checked rules) = true) (s : Site) (mem : s ∈ sites) :
    (∀ v, short v s.emitted = true ↔ v ∈ s.source) ∧
    switchOn s.key rules = pick rules s.key ∧
    pick rules s.key ∈ s.source ∧ short (switchOn s.key rules) s.emitted = true := by
  have h := List.all_eq_true.mp ok s mem
  simp only [checked,Bool.and_eq_true,beq_iff_eq] at h
  refine ⟨fun v => h.1.symm ▸ accepted v s.emitted,switched _ _,?_,h.2⟩
  rw [h.1,← switched,← accepted]
  exact h.2

/-- Observable exits from ALUExceptionReturn up to the first call into the
    privileged restore or EndOfInstruction. Nesting matters when EL2 wins. -/
inductive Exit where
  | undef (line : Nat)
  | finish
  | restore (address : BitVec 32)
  | assertion
  deriving DecidableEq

def alu (el mode : Nat) (address : BitVec 32) (reply : Reply) : Exit :=
  if el = 2 then .undef 42341
  else if mode = 16 ∨ mode = 31 then
    if reply = 2 then .undef 42347 else if reply = 4 then .finish else .assertion
  else .restore address

def emitted (el mode : Nat) (address : BitVec 32) (reply : Reply) : Exit :=
  if el == 2 then .undef 42341
  else if (if mode == 16 then true else mode == 31) then
    if short reply [2,4] then
      if reply != 2 then .finish else .undef 42347
    else .assertion
  else .restore address

theorem alu_exact (el mode : Nat) (address : BitVec 32) (reply : Reply) :
    emitted el mode address reply = alu el mode address reply := by
  by_cases h : reply = 2
  · simp [emitted,alu,short,h]
  · by_cases n : reply = 4
    · simp [emitted,alu,short,n]
    · simp [emitted,alu,short,h,n]

#print axioms switched
#print axioms accepted
#print axioms guarded
#print axioms alu_exact
end NiuePay.IntegratedPolicy
