namespace Entry@0@
open Norito.Release.SlotArguments
def depth (p : Nat) : Nat := @1@
def facts (p : Nat) : List Fact := @2@
def bytes : Nat → Nat
@7@
  | _ => 0
def code : List (Nat × Nat) := [@4@]
def f : Body := ⟨@0@,@3@,code,depth,facts⟩
def sites : List Site := [@5@]
def owns := @6@
theorem first : entryOK f = true := by decide +kernel
theorem edges : f.code.all (localOK env f) = true := by decide +kernel
theorem stores : sites.all (siteOK f owns bytes) = true := by decide +kernel
theorem addresses {roots d regs s} (site : s ∈ sites) (run : Run env f roots ⟨s.pc,d⟩ regs) :
    regs s.base + BitVec.ofInt 64 s.offset = BitVec.ofInt 64 (roots s.root + s.rootOffset) ∧
    Norito.Release.LinkSlotMemory.decodeWrite s.word = some (.immediate s.base s.offset s.width) ∧
    (if s.root == 31 then s.rootOffset+s.width ≤ Norito.Release.LinkSlotMemory.limit owns
     else 0 ≤ s.rootOffset ∧ s.rootOffset+s.width ≤ bytes s.root) :=
  effectiveAddress first edges run (List.all_eq_true.mp stores _ site)
theorem savedByte {roots d regs s top} {a b : Int → BitVec 8} (site : s ∈ sites)
    (run : Run env f roots ⟨s.pc,d⟩ regs)
    (mapped : 0 ≤ roots s.root+s.rootOffset ∧ roots s.root+s.rootOffset < 2^64)
    (effect : let addr : Int := (regs s.base + BitVec.ofInt 64 s.offset).toNat
              Norito.Release.LinkSlotMemory.writesWithin a b addr (addr+s.width))
    (privateStack : roots 31 + Norito.Release.LinkSlotMemory.limit owns ≤ top-8)
    (separation : s.root ≠ 31 → roots s.root + bytes s.root ≤ top-8 ∨ top ≤ roots s.root) :
    Norito.Release.LinkSlotMemory.savedBytes a b top :=
  checkedBytes first edges run (List.all_eq_true.mp stores _ site) mapped effect privateStack separation
#print axioms addresses
#print axioms savedByte
end Entry@0@
