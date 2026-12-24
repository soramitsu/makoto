import CoreVCNativeInventory

/-! Unique outcomes for ranked call tables and the order of certified payloads. -/
namespace Makoto.S1.CoreVC.Native
open Bridge Windows NativeProof EvidenceReplay
set_option autoImplicit false
set_option maxHeartbeats 3000000

variable {k other : DirectAffineGoal.Kernel} {base base' : Bytes} {inv : Inventory}
  {rs rs' : List Receipt}

/-- The rank supplies one successful stack budget. Determinism covers every
successful checked or erased call, including those at smaller budgets. -/
theorem acyclic {ds q : Schema.Program} {bytes : CoreBytes.Bytes}
    {rank : Calls.Rank} {n i : Nat} {f : Schema.Func} {b : Body} {args : List Int}
    (read : CoreBytes.Projected bytes Schema.decode ds)
    (accepted : Calls.accepts ds rank n inv = true)
    (ok : Each (Certified k base) inv.goals rs)
    (observed : CoreBytes.Projected bytes Schema.decode q)
    (index : 5 ≤ i) (nonentry : q.entry ≠ some i) (pos : q.fns[i]? = some f)
    (seen : body f = some b) (adm : Admitted f b args) :
    (rs.map Receipt.bytes).Nodup ∧
    ∃ t x, Calls.Answer f b args t x ∧ ∀ out, Calls.Rec.Runs q i args out ↔ out = (t,x) := by
  refine ⟨(ledger (Calls.accepted_iff.mp accepted).2 ok).2.1,?_⟩
  have checked : Calls.Checked q rank n := calls_from_bytes read accepted ok q observed
  have h := checked.2 i f pos
  rw [if_neg (Nat.not_lt.mpr index),if_neg (fun e => nonentry (beq_iff_eq.mp e))] at h
  obtain ⟨_,_,decoded,correct⟩ := h
  cases Option.some.inj (seen.symm.trans decoded)
  obtain ⟨t,x,answer,all⟩ := correct args adm
  have run : Calls.Rec.Runs q i args (t,x) :=
    ⟨n,rank i + 1,.inl (all n _ (Nat.le_refl _) (Nat.lt_succ_self _)).1⟩
  exact ⟨t,x,answer,fun out =>
    ⟨fun reached => Calls.Rec.deterministic reached run,fun eq => eq.symm ▸ run⟩⟩

private theorem same_order {gs : List Goal} (unique : (gs.map Goal.id).Nodup)
    (first : Each (Certified k base) gs rs) (second : Each (Certified other base') gs rs')
    (perm : (rs.map Receipt.bytes).Perm (rs'.map Receipt.bytes)) :
    rs.map Receipt.bytes = rs'.map Receipt.bytes := by
  induction first generalizing rs' with
  | nil => cases second; rfl
  | @cons g r gs rs head _ ih =>
    cases second with
    | @cons _ s _ rest _ tail =>
      simp only [List.map_cons,List.nodup_cons] at unique
      simp only [List.map_cons] at perm ⊢
      have eq : r.bytes = s.bytes := by
        rcases List.mem_cons.mp (perm.subset List.mem_cons_self) with same | later
        · exact same
        have found := List.mem_map_of_mem (f := fun raw => (identityOf raw).map Prod.fst) later
        simp only [names tail,head.read,Option.map_some] at found
        obtain ⟨id,hit,h⟩ := List.mem_map.mp found
        exact False.elim (unique.1 ((Option.some.inj h) ▸ hit))
      rw [eq] at perm ⊢
      exact congrArg (List.cons s.bytes) (ih unique.2 tail perm.cons_inv)

/-- A different assignment of these bytes to the same ordered goals cannot
be certified, even if the proposed proof base and checker may differ. -/
theorem permutation (fmt : formatted inv = true)
    (first : Each (Certified k base) inv.goals rs)
    (second : Each (Certified other base') inv.goals rs')
    (perm : (rs.map Receipt.bytes).Perm (rs'.map Receipt.bytes)) :
    rs.map Receipt.bytes = rs'.map Receipt.bytes := by
  simp only [formatted,Bool.and_eq_true,decide_eq_true_eq] at fmt
  exact same_order fmt.1.1.2 first second perm

#print axioms acyclic
#print axioms permutation
end Makoto.S1.CoreVC.Native
