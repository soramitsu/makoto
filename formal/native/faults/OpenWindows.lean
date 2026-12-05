import FieldWindows
import ScalarWindows

namespace Norito.Native.Diagnostics.OpenWindows
open Norito.Native.Diagnostics

inductive Action | stop | fail | more deriving DecidableEq

/-- The compact get_prefix lifter identifies the exact returned X10 at each byte load.
    X10 is cursor+digit+1; the guard at subsequent digits compares cursor+digit to end. -/
def scan (act : Nat → Nat → Action) (input : Nat → Fin 256) (cursor stop : Nat) :
    Nat → Nat → Option Nat
  | 0, _ => none
  | n+1, digit =>
    if cursor+digit < stop then
      match act digit (input (cursor+digit)).val with
      | .stop => some (cursor+digit+1)
      | .fail => none
      | .more => scan act input cursor stop n (digit+1)
    else none

theorem scanBound (act input cursor stop fuel digit next)
    (success : scan act input cursor stop fuel digit = some next) : next ≤ stop := by
  induction fuel generalizing digit with
  | zero => simp [scan] at success
  | succ n ih =>
    simp only [scan] at success
    split at success <;> try contradiction
    split at success
    · cases success; omega
    · contradiction
    · exact ih _ success

/-- Fixed get_prefix forwards its indirect result slot to read_word. The latter's successful
    return stores cursor+8 after checking both unsigned subtraction and available width. -/
def result (act : Nat → Nat → Action) (input : Nat → Fin 256)
    (cursor stop len : Word) (layout : BitVec 32) : Option Nat :=
  if layout == 2 then
    if cursor ≤ stop && stop ≤ len then scan act input cursor.toNat stop.toNat 10 0 else none
  else if wordEntry 8 stop len && cursor ≤ stop && (8 : Word) ≤ stop-cursor
       then some ((cursor+8).toNat) else none

theorem bounded {act input cursor stop len layout next}
    (success : result act input cursor stop len layout = some next) : next ≤ stop.toNat := by
  unfold result at success
  split at success
  · split at success
    · exact scanBound _ _ _ _ _ _ _ success
    · contradiction
  · split at success
    · rename_i guard
      simp only [Bool.and_eq_true,decide_eq_true_eq] at guard
      have enough : 8 ≤ (stop-cursor).toNat := guard.2
      rw [BitVec.toNat_sub_of_le guard.1.2] at enough
      have upper := stop.isLt
      cases success
      change (cursor.toNat+8)%2^64 ≤ stop.toNat
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · contradiction

/-- These are the reachable paths from entry to the underflow branch. The two public wrappers
    use X20 for the caller's end, and the private entry uses X21. Both save the slice descriptor
    and use SP+8 as a private 24-byte indirect result. -/
def recipeFor (privateEntry : Bool) (helper nonePC dest : Nat) : List FieldWindows.Inst :=
  if privateEntry then
    [0xd10183ff,0xa90357f6,0xa9044ff4,0xa9057bfd,0x910143fd,0xaa0403f4,0xaa0203f5,0xaa0803f3,
     0x3dc00000,0x3d800be0,0x2a0303f6,0xf1000adf,0x1a9f17e3,0x910023e8,0x910083e0,.bl helper,
     0x394023e8,.cb 0x34000008 nonePC,0xf9400fe8,0xeb0802aa,.cond 3 dest]
  else
    [0xd101c3ff,0xa90457f6,0xa9054ff4,0xa9067bfd,0x910183fd,0xaa0203f4,0xaa0803f3,0x3dc00000,
     0x3d800fe0,0x2a0303f5,0xf1000abf,0x1a9f17e3,0x910023e8,0x9100c3e0,.bl helper,0x394023e8,
     .cb 0x34000008 nonePC,0xf9400fe8,0xeb08028a,.cond 3 dest]

def matchesPath (code : Array Nat) (base : Nat) (recipe : List FieldWindows.Inst) (dest : Nat)
    (path : List Nat) := path == List.range recipe.length ++ [dest] &&
  FieldWindows.matchRule code base (0,recipe)

def certificate (code : Array Nat) (base helper nonePC dest : Nat) (privateEntry : Bool) :=
  (ScalarWindows.paths code dest (code.size+1) 0).any fun paths =>
    !paths.isEmpty && paths.all (matchesPath code base (recipeFor privateEntry helper nonePC dest) dest)

def underflow (code : Array Nat) (base helper nonePC dest : Nat) (privateEntry : Bool)
    (trace : List Nat) (act : Nat → Nat → Action) (input : Nat → Fin 256)
    (cursor stop len : Word) (layout : BitVec 32) :=
  if matchesPath code base (recipeFor privateEntry helper nonePC dest) dest trace then
    (result act input cursor stop len layout).any fun next => arithTaken .sub stop.toNat next
  else true

theorem fromEntry {code base helper nonePC dest privateEntry trace}
    (cert : certificate code base helper nonePC dest privateEntry = true)
    (r : ScalarWindows.Trace code dest 0 trace) (act input cursor stop len layout) :
    underflow code base helper nonePC dest privateEntry trace act input cursor stop len layout = false := by
  cases hp : ScalarWindows.paths code dest (code.size+1) 0 with
  | none => simp [certificate,hp] at cert
  | some paths =>
    have mem := ScalarWindows.pathsComplete r hp
    simp [certificate,hp] at cert
    simp only [underflow,cert.2 trace mem,if_true]
    cases success : result act input cursor stop len layout with
    | none => rfl
    | some next =>
      have fit := bounded success
      simp [arithTaken,fit]

end Norito.Native.Diagnostics.OpenWindows
