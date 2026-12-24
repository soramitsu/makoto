import MemoryCallsOffsets

/-! For every inspected memory request, use the observed slices and
zero suffixes of the reached ExtendReg programs when an offset register
is needed. X_read means the low 64 bits of xreg (including XZR). -/
namespace NiuePay.MemoryCalls.UXTX
open RetailDecode (Registers xreg cut)
open SailMemory (Offset Plan)
open SailFields (Call)
open SailControl (trunc)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 80000000

def run (r : Registers) (q : Code) :=
  cut (cut (xreg r q.1) 64) q.2.1 <<< q.2.2

def offset (c : Bool) (r : Registers) : Offset → Option Nat
  | .imm n => some (cut n 64)
  | .reg i factor => (observed c i factor).map (run r)

def expected (m k : Nat) : Code := if k == 1 then (m,64,0) else (m,61,3)

def known : Offset → Bool
  | .imm _ => true
  | .reg m k => (k == 1 || k == 8) && decide (observed false m k = some (expected m k)) &&
      decide (observed true m k = some (expected m k))

theorem table (tag : Nat) (lo : 17 ≤ tag) (hi : tag ≤ 22) :
    (Observed.rows tag).all (fun x => ((Body.access (tag,x.1)).bind Plan.offset).any known) =
      true := by
  have h : tag = 17 ∨ tag = 18 ∨ tag = 19 ∨ tag = 20 ∨ tag = 21 ∨ tag = 22 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem agrees (r : Registers) (c : Bool) (d : Offset) (ok : known d = true) :
    offset c r d = some (cut (Offset.value r d) 64) := by
  cases d with
  | imm n => rfl
  | reg m k =>
    simp only [known,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
    have h : observed c m k = some (expected m k) := by
      cases c
      · exact ok.1.2
      · exact ok.2
    rw [offset,h,Option.map_some,run,Offset.value]
    rcases ok.1.1 with rfl|rfl
    · simp [expected,trunc]
    · change some (cut (cut (xreg r m) 64) 61 <<< 3) = some (cut (xreg r m * 8) 64)
      simp only [trunc,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide : 61 ≤ 64)),
        Nat.shiftLeft_eq]
      exact congrArg some (Nat.mul_mod_mul_right 8 (xreg r m) (2^61)).symm

theorem reached {pc : Nat} {req : Call} {p : Plan} {tree : Effects.Tree}
    (plan : Body.action pc req = some (.mem p)) (hit : Effects.lookup req = some tree) :
    ∃ d, p.offset = some d ∧ ∀ c r, offset c r d = some (cut (Offset.value r d) 64) := by
  obtain ⟨lo,hi,access⟩ := fromMemory plan
  obtain ⟨d,off,_,_,found⟩ := bound plan hit
  obtain ⟨x,got,_⟩ := Option.map_eq_some_iff.mp found
  have matched := List.find?_some got
  have key : x.1 = req.2 := beq_iff_eq.mp matched
  have good := List.all_eq_true.mp (table req.1 lo hi) x (List.mem_of_find?_eq_some got)
  simp only [key,access,Option.bind_some,off,Option.any] at good
  exact ⟨d,off,fun c r => agrees r c d good⟩

#print axioms table
#print axioms agrees
#print axioms reached
end NiuePay.MemoryCalls.UXTX
