namespace Aliases@0@
open Norito.Release.SlotArguments Norito.Release.SlotStackAliases
def depth (p : Nat) : Nat := @1@
def f : Body := ⟨@0@,@2@,[@3@],depth,fun _ => []⟩
def facts (p : Nat) : FactSet := @4@
def owns := @5@
def stores : List Store := [@6@]
theorem first : facts f.start = [] ∧ f.depth f.start = 0 := by decide +kernel
theorem edges : f.code.all (Norito.Release.SlotStackAliases.rowOK env f facts) = true := by decide +kernel
theorem spans : stores.all (Norito.Release.SlotStackAliases.siteOK f facts owns) = true := by decide +kernel
theorem savedBytes {s d roots regs top} {a b : Int → BitVec 8}
    (site : s ∈ stores) (run : AliasRun env f roots ⟨s.pc,d⟩ regs)
    (mapped : ∀ off ∈ s.origins, 0 ≤ roots 31+off+s.offset ∧ roots 31+off+s.offset < 2^64)
    (effect : let addr : Int := (regs s.base + BitVec.ofInt 64 s.offset).toNat
              Norito.Release.LinkSlotMemory.writesWithin a b addr (addr+s.width))
    (frame : roots 31 + Norito.Release.LinkSlotMemory.limit owns ≤ top-8) :
    Norito.Release.LinkSlotMemory.savedBytes a b top :=
  Norito.Release.SlotStackAliases.intact first edges (List.all_eq_true.mp spans _ site) run mapped effect frame
#print axioms savedBytes
end Aliases@0@
