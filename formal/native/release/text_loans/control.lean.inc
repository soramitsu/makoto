import Lean
import TextObject
import Flow
import Makoto.Utf8
set_option linter.unusedVariables false
set_option maxRecDepth 64000
set_option maxHeartbeats 4000000
@0@open Norito.Native.Flow
def env : Env := ⟨#@1@,#@2@,#@3@,#@4@⟩
def raw : Array Nat := #@5@
def f : Routine := ⟨@6@,@7@, (List.range raw.size).map (fun i => (@6@+4*i,raw[i]!)), fun p => @8@⟩
theorem flowChecked : check env f = true := by decide +kernel
def entersThroughGuard (pair : Nat × Nat) : Bool :=
  match eval env f.start f.finish pair.2 ⟨pair.1,f.depth pair.1⟩ with
  | none => false
  | some es => es.all fun e => match e with
    | .localStep q => !(q.pc > @9@ && q.pc ≤ @10@) || q.pc == pair.1+4
    | _ => true
theorem noBypass : f.code.all entersThroughGuard = true := by decide +kernel
def rejectedNext (cmpWord branch pc : Nat) (n room : BitVec 64) : Option Nat := do
  guard (cmpWord == 0xeb0b011f && branch &&& 0xff00001f == 0x54000008)
  -- CMP X8,X11 followed by B.HI takes the edge when unsigned X8 exceeds X11.
  if n > room then target pc (bits branch 5 19) 19 else some (pc+4)
