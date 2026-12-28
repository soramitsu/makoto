theorem savedBytes @0@ (which : Fin sites.length) (fired : event layout tag ordering empty success utf failed compact = which.val+1)
    (ptr pos cap top : Nat) (classed : roomClass pos cap = ordering.val) (mapped : ptr+cap < 2^64)
    (regs : Nat → BitVec 64) (base : regs sites[which].base = BitVec.ofNat 64 ptr)
    (cursor : regs sites[which].idx = BitVec.ofNat 64 pos) (a b : Nat → UInt8)
    (write : ∀ p, p ≠ (regs sites[which].base+regs sites[which].idx).toNat → b p = a p)
    (loan : ptr+cap ≤ top-8 ∨ top ≤ ptr) (p : Nat) (lo : top-8 ≤ p) (hi : p < top) :
    storeOK code sites[which] = true ∧ b p = a p := by
  have chosen := below layout tag ordering empty success utf failed compact (by omega)
  exact ⟨List.all_eq_true.mp words _ (List.getElem_mem _),
    addressIntact (room (classed.trans chosen)) mapped regs _ base cursor a b write loan p lo hi⟩
