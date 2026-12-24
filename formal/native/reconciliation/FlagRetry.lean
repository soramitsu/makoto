import DecodeRetry
namespace NiuePay.FlagWrite
open NiuePay.TopControl
open NiuePay.TopControl.Retry
set_option autoImplicit false

/-- Stop at the first non-retry call. The intervening decoder checks
three successive aliases before any architectural access. -/
def flagRequest (c : Bool) : Execute Calls := fun fn xs w =>
  let s := {w with aux := w.aux ++ [(w.see,fn,xs)]}
  let see := match fn,xs with
    | "zdecode_msr_imm_aarch64_instrs_system_register_cpsr", [op2, _, op1] =>
      let pair (n : Nat) := if c then (if op1 == 0 then op2 == n else false)
                            else op1 == 0 && op2 == n
      pair 0 || pair 1 || pair 2
    | _,_ => false
  if see then .thrown s ⟨0,0⟩ else .stop s

def path (emit : Bool) (word : Nat) : Option (Int × Calls) :=
  let start : World Calls := { initial 0 with reg := fun r => match r with
      | .pc => 12
      | .cond => 14
      | _ => 0 }
  match run (if emit then patched else sail) (connected (flagRequest emit) external emit)
             7 .decode [0,word] start with
  | .stop w => some (w.see,w.aux)
  | _ => none

end NiuePay.FlagWrite
