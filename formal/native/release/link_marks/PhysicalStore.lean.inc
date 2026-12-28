namespace Entry@0@
theorem bases : sites.all (fun s => decide (s.base ≠ 31)) = true := by decide +kernel
theorem physical {roots d regs s op} (atSite : s ∈ sites) (run : Run env f roots ⟨s.pc,d⟩ regs)
    (decoded : Norito.Release.StoreEffects.decode s.word = some (some op))
    (top : Nat) (valid : top ≤ 2^64)
    (mapped : 0 ≤ roots s.root+s.rootOffset ∧ roots s.root+s.rootOffset < 2^64)
    (stack : roots 31 + Norito.Release.LinkSlotMemory.limit owns ≤ (top : Int)-8)
    (loan : s.root ≠ 31 → roots s.root+bytes s.root ≤ 2^64 ∧
        (roots s.root+bytes s.root ≤ (top : Int)-8 ∨ (top : Int) ≤ roots s.root))
    (vec : Nat → BitVec 128) (sp : W) (mem : Norito.Release.Guards.Memory) (p : Nat)
    (lo : top-8 ≤ p) (hi : p < top) :
    execute op regs vec sp mem (BitVec.ofNat 64 p) = mem (BitVec.ofNat 64 p) := by
  obtain ⟨addr,shape,bound⟩ := addresses atSite run
  exact physicalStore (of_decide_eq_true (List.all_eq_true.mp bases s atSite)) addr shape bound
      decoded top valid mapped stack loan vec sp mem p lo hi
#print axioms physical
end Entry@0@
