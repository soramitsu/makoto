import ShaLoans
open Norito.Native.Flow Norito.Native.ShaLoans
set_option maxRecDepth 524288
set_option maxHeartbeats 0
@0@
def start := @1@
def code : Array Nat := #[@2@]
def depth (p : Nat) : Nat := @3@
def fp (pc : Nat) : Option Int := if @4@ < pc && pc ≤ @5@ then some (@6@) else none
def f : Routine := ⟨start, start+4*code.size,
  (List.range code.size).map (fun i => (start+4*i,code[i]!)),depth⟩
def sites : List Nat := [@7@]
theorem frameInvariant : check env f = true := by decide +kernel
theorem initialFrame : fp f.start = none := by decide +kernel
theorem allEdges : f.code.all (edgeOK env f fp sites) = true := by decide +kernel
def atPC (pc : Nat) := code[(pc-start)/4]!
def args (pc dest : Nat) := arguments pc (atPC (pc-8)) (atPC (pc-4)) (atPC pc) (depth pc) dest (fp pc)
