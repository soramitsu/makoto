import FieldWindows
import ScalarWindows

namespace Norito.Native.Diagnostics.UtfEntryFaults

/-- The four range branches precede the optimized verifier, including the duplicate
    checks on the cold edge. All other conditional branches can take either edge.
    BL to the one reachable Darwin memcpy stub can return at the following word. -/
def successors (code : Array Nat) (base copy : Nat) (rev beyond : Bool) (pc : Nat) : Option (List Nat) := do
  let w ← code[pc]?
  if w >>> 26 == 37 then
    guard (relative (base+4*pc) (bits w 0 26) 26 4 == some copy)
    return [pc+1]
  if w &&& 0x7e000000 == 0x36000000 then
    return [pc+1,←relative pc (bits w 5 14) 14 1]
  match ← ScalarWindows.succ pc w with
  | .stop => return []
  | .one q => return [q]
  | .two fall taken =>
    if pc == 7 || pc == 16 then return [if rev then taken else fall]
    if pc == 9 || pc == 18 then return [if beyond then taken else fall]
    return [fall,taken]

def allowed (rev beyond : Bool) (pc : Nat) :=
  if rev then decide (pc ≤ 7 ∨ (14 ≤ pc ∧ pc ≤ 16) ∨ (259 ≤ pc ∧ pc ≤ 261))
  else if beyond then decide (pc ≤ 9 ∨ (14 ≤ pc ∧ pc ≤ 18) ∨ (259 ≤ pc ∧ pc ≤ 261))
  else decide (pc ≤ 13 ∨ (27 ≤ pc ∧ pc ≤ 126) ∨ (216 ≤ pc ∧ pc ≤ 265))

def closed (code : Array Nat) (base copy : Nat) (rev beyond : Bool) :=
  (List.range 271).all fun p =>
    !allowed rev beyond p || (successors code base copy rev beyond p).any fun qs =>
      qs.all fun q => allowed rev beyond q && (p < 27 || 27 ≤ q)

/-- X1=start, X2=end, and X8=length remain unchanged between the first and the
    repeated comparisons on either rejected edge. The returning fast region never
    re-enters these offset checks, where X1 and X2 denote original ABI values. -/
def prefixCode (code : Array Nat) (base : Nat) :=
  FieldWindows.matchRule code base (0,[0xd10203ff,0xa9077bfd,0x9101c3fd,0x3dc00000,
    0x3c9e03a0,0xf85e83a8,0xeb01005f,.cond 3 14,0xeb08005f,.cond 8 14,0xeb010042,.cond 1 27,
    0x52800020,.b 259,0x52800000,0xeb01005f,.cond 3 259,0xeb08005f,.cond 8 259,0xeb01005f,.cond 9 49])

def certificate (code : Array Nat) (base copy : Nat) :=
  code.size == 271 && prefixCode code base && [false,true].all (fun rev =>
    [false,true].all (fun beyond => closed code base copy rev beyond))

inductive Reach (code : Array Nat) (base copy : Nat) (start stop len : Word) : Nat → Prop where
  | entry : Reach code base copy start stop len 0
  | hop {p q qs} (prev : Reach code base copy start stop len p)
      (step : successors code base copy (decide (stop < start)) (decide (len < stop)) p = some qs)
      (edge : q ∈ qs) : Reach code base copy start stop len q

theorem allowedBound {r b : Bool} {pc : Nat} (h : allowed r b pc = true) : pc < 271 := by
  cases r <;> cases b <;> simp [allowed] at h <;> omega

theorem noDiagnostic {code base copy start stop len pc}
    (good : certificate code base copy = true) (r : Reach code base copy start stop len pc) : pc < 271 := by
  let rev := decide (stop < start)
  let beyond := decide (len < stop)
  have closure : closed code base copy rev beyond = true := by
    simp only [certificate,Bool.and_eq_true,List.all_cons,List.all_nil,Bool.and_true] at good
    cases hr : rev <;> cases hb : beyond
    · exact good.2.1.1
    · exact good.2.1.2
    · exact good.2.2.1
    · exact good.2.2.2
  apply allowedBound (r:=rev) (b:=beyond)
  induction r with
  | entry => cases rev <;> cases beyond <;> decide
  | @hop p q qs _ step edge ih =>
    have c := List.all_eq_true.mp closure p (List.mem_range.mpr (allowedBound ih))
    change successors code base copy rev beyond p = some qs at step
    simp only [ih,Bool.not_true,Bool.false_or,step,Option.any_some] at c
    have z := List.all_eq_true.mp c q edge
    simp only [Bool.and_eq_true] at z
    exact z.1

end Norito.Native.Diagnostics.UtfEntryFaults
