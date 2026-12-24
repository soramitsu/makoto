import CoreVCRecTable

/-! A budget-free relation for the two interpreters. Every successful
evaluation has one and the same output, including successes at depth
bounds smaller than those obtained by the termination argument. -/
namespace Makoto.S1.CoreVC.Calls.Rec
open Bridge Windows
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

variable {ds : Schema.Program} {r : Rank} {i n m depth more : Nat}
  {f : Schema.Func} {b : Body} {args : List Int} {u v : State × Int}

def Runs (ds : Schema.Program) (i : Nat) (args : List Int) (out : State × Int) :=
  ∃ m d, dispatch ds m d i args = some out ∨ direct ds m d i args = some out

theorem extends_direct (ds : Schema.Program) (budget : n ≤ m) (stackBudget : depth ≤ more) :
    Extends (direct ds n depth) (direct ds m more) := by
  induction depth generalizing more with
  | zero => intro _ _ _ h; contradiction
  | succ d ih =>
    cases more with
    | zero => omega
    | succ k =>
      intro i args out ran
      rw [direct] at ran ⊢
      obtain ⟨f,pos,ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨b,read,ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨s,done,final⟩ := Option.bind_eq_some_iff.mp ran
      have h := execute_extends (ih (Nat.le_of_succ_le_succ stackBudget)) budget done
      exact Option.bind_eq_some_iff.mpr ⟨f,pos,Option.bind_eq_some_iff.mpr ⟨b,read,
        Option.bind_eq_some_iff.mpr ⟨s,h,final⟩⟩⟩

theorem unmonitored (h : Runs ds i args u) :
    ∃ n d, direct ds n d i args = some u := by
  obtain ⟨n,d,done⟩ := h
  exact ⟨n,d,done.elim ((stable ds (Nat.le_refl _) (Nat.le_refl _)).2) id⟩

theorem deterministic (a : Runs ds i args u) (b : Runs ds i args v) : u = v := by
  obtain ⟨n,d,left⟩ := unmonitored a
  obtain ⟨m,e,right⟩ := unmonitored b
  have f := extends_direct ds (Nat.le_max_left n m) (Nat.le_max_left d e) left
  have g := extends_direct ds (Nat.le_max_right n m) (Nat.le_max_right d e) right
  exact Option.some.inj (f.symm.trans g)

/-- No evaluation oracle, stack cutoff or preselected outcome appears
in the conclusion. The quantified result includes the complete frame. -/
theorem outcome (good : Checked ds n) (index : 5 ≤ i) (nonentry : ds.entry ≠ some i)
    (pos : ds.fns[i]? = some f) (seen : body f = some b) (adm : Admitted f b args) :
    ∃ t x, Answer f b args t x ∧ ∀ out, Runs ds i args out ↔ out = (t,x) := by
  have h := good.2 i f pos
  rw [if_neg (Nat.not_lt.mpr index),if_neg (fun e => nonentry (beq_iff_eq.mp e))] at h
  obtain ⟨_,other,read,ok⟩ := h
  cases Option.some.inj (seen.symm.trans read)
  obtain ⟨t,x,d,answer,all⟩ := ok args adm
  have run : Runs ds i args (t,x) := ⟨n,d,.inl (all n d (Nat.le_refl _) (Nat.le_refl _)).1⟩
  exact ⟨t,x,answer,fun out => ⟨fun reached => deterministic reached run,fun eq => eq.symm ▸ run⟩⟩

theorem semantic {bytes : CoreBytes.Bytes} {inv : Inventory}
    (read : CoreBytes.Projected bytes Schema.decode ds)
    (ok : accepts ds r n inv = true) (valid : Valid inv.goals)
    {q : Schema.Program} (observed : CoreBytes.Projected bytes Schema.decode q)
    (index : 5 ≤ i) (nonentry : q.entry ≠ some i) (pos : q.fns[i]? = some f)
    (seen : body f = some b) (adm : Admitted f b args) :
    ∃ t x, Answer f b args t x ∧ ∀ out, Runs q i args out ↔ out = (t,x) :=
  outcome (from_bytes read ok valid q observed) index nonentry pos seen adm

#print axioms semantic
end Makoto.S1.CoreVC.Calls.Rec
