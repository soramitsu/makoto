import FieldWindows
import ScalarWindows

namespace Norito.Native.Diagnostics.LiteralParseFault

/-- X20 holds the incoming tag length. All instructions after its initial pair-load
    preserve it until the overflow comparison, including the two returning Darwin ABI calls.
    The TBZ at word 35 tests bit zero of the UTF result and branches to word 95. -/
def recipe (code : Array Nat) (base utf crc fault : Nat) :=
  code.size == 103 && fault == 103 && FieldWindows.matchRule code base (0,[
    0xd10143ff,0xa9015ff8,0xa90257f6,0xa9034ff4,0xa9047bfd,0x910103fd,0xa9405009,0x3dc00020,
    0x3d8003e0,0xf94007f6,0xf1001eca,0xfa4a2282,.cond 8 87,0xf94003f7,0x38746aea,0x7100e95f,
    .cond 1 87,0xd10016d3,0x38736aea,0x71008d5f,.cond 1 87,.cb 0xb4000014 30,0xaa1403ea,0xaa1703eb,
    0x3840156c,0x3840152d,0x6b0d019f,.cond 1 87,0xf100054a,.cond 1 24,0xaa0803f5,0x910003e0,
    0xd2800001,0xaa1303e2,.bl utf,0x36000780,0x910003e0,0xaa1303e1,.bl crc,0x2a0003e8,
    0x8b1602e9,0x385fc12a,0xd34cfd0b,0x1100dd6c,0x321c056b,0x7140281f,0x1a8c316b,0x6b0b015f,
    .cond 1 95,0x385fd12a,0xd3482d0b,0x1100dd6c,0x321c056d,0xf100297f,0x1a8c31ab,0x6b0b015f,
    .cond 1 95,0x385fe12a,0xd3441d0b,0x1100dd6c,0x321c056d,0xf100297f,0x1a8c31ab,0x6b0b015f,
    .cond 1 95,0x385ff129,0x92400d08,0x1100dd0a,0x321c050b,0xf100291f,0x1a8a3168,0x6b08013f,
    .cond 1 95,0xb100069f,.cond 0 fault,0x91000688,0xb90006bf,0xb80012bf,0x52800029,0x390002a9,
    0xa900cea8,0xa9447bfd,0xa9434ff4,0xa94257f6,0xa9415ff8,0x910143ff,0xd65f03c0,0xa9007d1f,
    0xf900091f,0xa9447bfd,0xa9434ff4,0xa94257f6,0xa9415ff8,0x910143ff,0xd65f03c0,0xa9007ebf,
    0xf9000abf,0xa9447bfd,0xa9434ff4,0xa94257f6,0xa9415ff8,0x910143ff,0xd65f03c0])

/-- Calls may return arbitrary data and every byte comparison may succeed or fail.
    Only the entry capacity check and the final CMN condition constrain this graph. -/
def edges (pass wrap : Bool) (pc : Nat) : List Nat :=
  if pc = 12 then
    if pass then [13] else [87]
  else if pc = 74 then if wrap then [103] else [75]
  else if pc ∈ [16,20,27] then [pc+1,87]
  else if pc = 21 then [22,30]
  else if pc = 29 then [30,24]
  else if pc ∈ [35,48,56,64,72] then [pc+1,95]
  else if pc ∈ [86,94,102] ∨ 103 ≤ pc then [] else [pc+1]

def decoded (code : Array Nat) (pass wrap : Bool) (pc : Nat) : Option (List Nat) := do
  let w ← code[pc]?
  if w &&& 0x7e000000 == 0x36000000 then
    return [pc+1,←relative pc (bits w 5 14) 14 1]
  match ← ScalarWindows.succ pc w with
  | .stop => return []
  | .one q => return [q]
  | .two fall taken =>
    if pc == 12 then return [if pass then fall else taken]
    if pc == 74 then return [if wrap then taken else fall]
    return [fall,taken]

def agrees (code : Array Nat) (pass wrap : Bool) :=
  (List.range 103).all fun p => decoded code pass wrap p == some (edges pass wrap p)

def certificate (code : Array Nat) (base utf crc fault : Nat) :=
  recipe code base utf crc fault && [false,true].all (fun pass =>
    [false,true].all (fun wrap => agrees code pass wrap))

inductive Reach (tag len : Word) : Nat → Prop where
  | entry : Reach tag len 0
  | hop {p q : Nat} (pre : Reach tag len p) (edge : q ∈ edges (decide (¬(len < 7 ∨ len-7 < tag))) (tag+1 == 0) p) : Reach tag len q

def safeAt (pass : Bool) (pc : Nat) :=
  decide (pc < 103) && (pass || decide (pc ≤ 12 ∨ 87 ≤ pc))

theorem allEdges (pass wrap : Bool) (consistent : pass = true → wrap = false) :
    (List.range 103).all (fun p => !safeAt pass p || (edges pass wrap p).all (safeAt pass)) = true := by
  cases pass <;> cases wrap <;> first | decide +kernel | simp at consistent

theorem capacity (tag len : Word) (pass : ¬(len < 7 ∨ len-7 < tag)) : tag < len := by
  have seven : (7 : Word) ≤ len := Nat.le_of_not_lt (not_or.mp pass).1
  have bound : tag.toNat ≤ (len-7).toNat := Nat.le_of_not_lt (not_or.mp pass).2
  rw [BitVec.toNat_sub_of_le seven] at bound
  change tag.toNat ≤ len.toNat - 7 at bound
  change 7 ≤ len.toNat at seven
  change tag.toNat < len.toNat
  omega

theorem increment (tag len : Word) (room : tag < len) : tag+1 ≠ 0 := by
  have hi := len.isLt
  change tag.toNat < len.toNat at room
  intro zero
  have toN := congrArg BitVec.toNat zero
  rw [BitVec.toNat_add] at toN
  change (tag.toNat+1)%2^64 = 0 at toN
  omega

theorem reachable {tag len : Word} {pc : Nat} (h : Reach tag len pc) :
    safeAt (decide (¬(len < 7 ∨ len-7 < tag))) pc = true := by
  let pass := decide (¬(len < 7 ∨ len-7 < tag))
  let wrap := tag+1 == 0
  have consistent : pass = true → wrap = false := by
    change decide _ = true → (tag+1 == 0) = false
    intro good
    have available := capacity tag len (of_decide_eq_true good)
    exact beq_eq_false_iff_ne.mpr (increment tag len available)
  have tbl := List.all_eq_true.mp (allEdges pass wrap consistent)
  induction h with
  | entry => simp [safeAt]
  | @hop p q _ edge ih =>
    change safeAt pass p = true at ih
    have valid : p < 103 := by
      have active := ih
      simp only [safeAt,Bool.and_eq_true,decide_eq_true_eq] at active
      exact active.1
    have ok := tbl p (List.mem_range.mpr valid)
    simp only [ih,Bool.not_true,Bool.false_or] at ok
    exact List.all_eq_true.mp ok _ edge

theorem noFault (tag len : Word) : ¬Reach tag len 103 := by
  intro h
  have inv := reachable h
  simp [safeAt] at inv

inductive MachineReach (code : Array Nat) (tag len : Word) : Nat → Prop where
  | entry : MachineReach code tag len 0
  | hop {p q qs} (pre : MachineReach code tag len p)
      (step : decoded code (decide (¬(len < 7 ∨ len-7 < tag))) (tag+1 == 0) p = some qs)
      (edge : q ∈ qs) : MachineReach code tag len q

theorem fromMachine {code base utf crc fault tag len pc} (cert : certificate code base utf crc fault = true)
    (trace : MachineReach code tag len pc) : Reach tag len pc := by
  let pass := decide (¬(len < 7 ∨ len-7 < tag))
  let wrap := tag+1 == 0
  have table : agrees code pass wrap = true := by
    simp only [certificate,Bool.and_eq_true,List.all_cons,List.all_nil,Bool.and_true] at cert
    cases pass <;> cases wrap
    · exact cert.2.1.1
    · exact cert.2.1.2
    · exact cert.2.2.1
    · exact cert.2.2.2
  induction trace with
  | entry => exact .entry
  | @hop p q qs _ step edge ih =>
    have valid := reachable ih
    simp only [safeAt,Bool.and_eq_true,decide_eq_true_eq] at valid
    have same := List.all_eq_true.mp table p (List.mem_range.mpr valid.1)
    change decoded code pass wrap p = some qs at step
    simp only [step,beq_iff_eq,Option.some.injEq] at same
    exact .hop ih (same ▸ edge)

end Norito.Native.Diagnostics.LiteralParseFault
