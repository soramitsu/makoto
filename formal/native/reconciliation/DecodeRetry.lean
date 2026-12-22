import TopVariant
import DispatchLink

/-! Use the actual one-retry wrapper. Record the selected arguments
at the boundary before the final instruction body. Only the tested
throwing paths of three earlier decoders are interpreted. -/
namespace NiuePay.TopControl.Retry
set_option autoImplicit false

abbrev Call := Int × String × List Nat
abbrev Calls := List Call

def throws (c : Bool) (cond : Nat) (fn : String) (xs : List Nat) : Bool :=
  match fn, xs with
  | "zdecode_aarch32_instrs_IT_T1enc_A_txt", [_,mask] => mask == 0
  | "zdecode_aarch32_instrs_B_T3enc_A_txt", [_,cc,_,_,_,_] =>
    cond == 14 && cc != 15 &&
      (if c then (7 &&& (cc >>> 1)) == 7 else cc / 2 % 8 == 7)
  | "zdecode_aarch32_instrs_MSR_i_A1enc_AS_txt", [cc,r,mask,_] =>
    cond == 14 && cc != 15 &&
      (if c then (if mask == 0 then r == 0 else false) else mask == 0 && r == 0)
  | _,_ => false

/-- Condition code 14 always passes. When the read is different or the
tested branch is not entered we stop at that body and make no prediction. -/
def request (c : Bool) : Execute Calls := fun fn xs w =>
  let s := {w with aux := w.aux ++ [(w.see,fn,xs)]}
  if throws c (w.reg .cond) fn xs then .thrown s ⟨0,0⟩ else .stop s

def external : Handler Calls := fun fn xs w =>
  if fn = "Halted" ∧ xs = [] then .ok w 0 0 else .outside .contract

inductive End where
  | entry (after : Int) (calls : Calls)
  | error (after : Int) (calls : Calls) (fault : Fault)
  | unsupported

def initial (mode : Nat) : World Calls :=
  { reg := fun r => match r with
      | .pc => if mode == 0 then 0 else 4096
      | .cond => 14
      | _ => 0
    see := -1
    aux := [] }

def follow (c : Bool) (mode word : Nat) : End :=
  match run (if c then patched else sail) (connected (request c) external c)
             7 .decode [mode,word] (initial mode) with
  | .stop w => .entry w.see w.aux
  | .thrown w e => .error w.see w.aux e
  | _ => .unsupported

end NiuePay.TopControl.Retry
