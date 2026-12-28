import ControlBounds
namespace FieldProgress
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
def entryPC := @0@
def raw : Array Nat := #[@2@]
def env : Norito.Native.Flow.Env := ⟨#[],#[@1@],#[],#[]⟩
open Norito.Release.Bounds Norito.Native.Flow
def walk (code : Array Nat) : Nat → Nat → List (Nat × Bool) → Option Nat
  | 0, _, _ => none
  | fuel+1, pc, guards => do
    guard (entryPC ≤ pc && (pc-entryPC)%4 == 0)
    let op ← decode env false entryPC (entryPC + 4*code.size) pc (← code[(pc-entryPC)/4]?)
    match op with
    | .ret => guard guards.isEmpty; return 1
    | .go dst => return 1 + (← walk code fuel dst guards)
    | .choose a b =>
      let (position, test) :: tail := guards | none
      guard (position == pc)
      return 1 + (← walk code fuel (if test then b else a) tail)
    | _ => none

@3@
@4@
theorem childSize (pos child lim r : Int) (_p : 0 ≤ pos) (_r : 0 ≤ r) (_space : pos+r ≤ child ∧ child ≤ lim ∧ lim < 18446744073709551616) : 0 ≤ child-(pos+r) ∧ child-(pos+r) < 18446744073709551616 := by omega
