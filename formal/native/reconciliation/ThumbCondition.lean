import ConditionSetup

/-! A T16 B T1 instruction outside an IT block. The condition stored by the
wrapper and the condition extracted by the decoder have distinct uses. -/

namespace NiuePay.TopControl.ThumbGate
set_option autoImplicit false
set_option maxHeartbeats 4000000

def instruction (cond imm : Nat) := 0xd000 + cond * 256 + imm

def field (word : Nat) := word / 256 % 16

theorem encoded (cond imm : Nat) (c : cond < 14) (i : imm < 256) :
    field (instruction cond imm) = cond := by
  unfold field instruction
  omega

theorem setup_eq : fromC = fromSail := by
  funext proc
  cases proc <;> rfl

variable {α : Type}

/-- Both extracted versions select 14 when IT[3:0] is clear. -/
theorem default_t16 (w : World α) (outside : w.reg .it % 16 = 0)
    (ext : Handler α) (n : Nat) :
    run fromSail ext (n+1) .condition [2] w = .ok w 14 0 ∧
    run fromC ext (n+1) .condition [2] w = .ok w 14 0 := by
  rw [setup_eq, and_self]
  simp [run,fromSail,fromSailTrees.n4,fromSailTrees.n3,fromSailTrees.n2,
        fromSailTrees.n0,eval,val,outside]

def details (w : World α) (word cond : Nat) : World α :=
  ((w.write .enc 2).write .opcode word).write .cond cond

theorem setter (w : World α) (ext : Handler α) (n word cond : Nat) :
    run fromSail ext (n+1) .details [2,word,cond] w = .ok (details w word cond) 0 0 ∧
    run fromC ext (n+1) .details [2,word,cond] w = .ok (details w word cond) 0 0 := ⟨rfl,rfl⟩

def prepare (p : Program) (ext : Handler α) (n word : Nat) (w : World α) : Outcome α :=
  match run p ext (n+1) .condition [2] w with
  | .ok u cond _ => run p ext (n+1) .details [2,word,cond] u
  | other => other

theorem stored (w : World α) (outside : w.reg .it % 16 = 0) (ext : Handler α)
    (n word : Nat) :
    prepare fromSail ext n word w = .ok (details w word 14) 0 0 ∧
    prepare fromC ext n word w = .ok (details w word 14) 0 0 ∧
    (details w word 14).reg .cond = 14 ∧ (details w word 14).reg .opcode = word := by
  unfold prepare
  rw [(default_t16 w outside ext n).1, (default_t16 w outside ext n).2]
  exact ⟨(setter w ext n word 14).1, (setter w ext n word 14).2, rfl, rfl⟩

def holds (flags code : Nat) : Bool :=
  let n := flags.testBit 3
  let z := flags.testBit 2
  let c := flags.testBit 1
  let v := flags.testBit 0
  let base := match code / 2 with
    | 0 => z
    | 1 => c
    | 2 => n
    | 3 => v
    | 4 => c && !z
    | 5 => n == v
    | 6 => (n == v) && !z
    | _ => true
  if code % 2 == 1 && code != 15 then !base else base

def matrix := (List.range 16).map fun flags =>
  (List.range 16).map fun code => (holds flags code).toNat

theorem always (flags : Nat) : holds flags 14 = true := by rfl

/-- The observed gate on entry to the in-range decoder, assuming the
intervening calls preserve the fetched condition. -/
theorem fetched_passes (w : World α) (word flags : Nat) :
    holds flags ((details w word 14).reg .cond) = true := by
  have h : (details w word 14).reg .cond = 14 := rfl
  rw [h,always]

theorem eq_field (flags imm : Nat) (ok : imm < 256) :
    holds flags (field (instruction 0 imm)) = flags.testBit 2 := by
  rw [encoded _ _ (by decide) ok]
  rfl

theorem ne_field (flags imm : Nat) (ok : imm < 256) :
    holds flags (field (instruction 1 imm)) = !(flags.testBit 2) := by
  rw [encoded _ _ (by decide) ok]
  rfl

theorem pair_disagrees (flags imm : Nat) (ok : imm < 256) :
    holds flags (field (instruction 0 imm)) ≠ holds flags 14 ∨
    holds flags (field (instruction 1 imm)) ≠ holds flags 14 := by
  rw [eq_field _ _ ok, ne_field _ _ ok, always]
  cases flags.testBit 2 <;> decide

/-- Columns are input NZCV and RAM halfword, fetched encoding and opcode,
current condition, IT, output flags, branch taken and kind, final PC, SEE,
extracted field, direct field predicate and actual ConditionPassed result. -/
def predict (cond flags : Nat) : List Nat :=
  let w := instruction cond 1
  let c := field w
  [flags,w,2,w,14,0,flags,(holds flags 14).toNat,5,4096+4+2,2852,c,
   (holds flags c).toNat,(holds flags 14).toNat]

def differing : Nat := ((List.range 14).flatMap fun c =>
  (List.range 16).filter fun flags => holds flags c != holds flags 14).length

theorem disagreement_count : differing = 112 := by rfl

theorem beq_zero_clear : predict 0 0 = [0,0xd001,2,0xd001,14,0,0,1,5,4102,2852,0,0,1] := by rfl
theorem bne_zero_set : predict 1 4 = [4,0xd101,2,0xd101,14,0,4,1,5,4102,2852,1,0,1] := by rfl

end NiuePay.TopControl.ThumbGate
