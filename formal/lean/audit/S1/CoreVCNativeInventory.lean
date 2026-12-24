import CoreVCNative
import CoreVCRecOutcomes
import CoreVCLoopOutcomes

/-! Bind every checked receipt to its position in a regenerated table.
The digest is an input to this result. The checker still has to prove
each proposition from the matching declarations and ordered hypotheses. -/
namespace Makoto.S1.CoreVC.Native
open Bridge Windows NativeProof EvidenceReplay
set_option autoImplicit false
set_option maxHeartbeats 3000000

def identityOf (raw : Bytes) : Option (String × Bytes × Bytes) := do
  let c ← original raw
  guard (c.translation = .direct)
  return (c.id, c.base, c.goal)

def sequenceOf (base : Bytes) (gs : List Goal) (rs : List Receipt) :=
  gs.zipWith (fun g r => (g.id,base,r.digest)) rs

variable {k : DirectAffineGoal.Kernel} {base : Bytes} {r : Receipt}
  {g : Goal} {gs : List Goal} {rs : List Receipt}

theorem Certified.read (ok : Certified k base g r) :
    identityOf r.bytes = some (g.id,base,r.digest) := by
  obtain ⟨c,read,eq,_,direct⟩ := ok.identity
  have id : c.id = g.id := congrArg Expected.id eq
  have b : c.base = base := congrArg Expected.base eq
  have h : c.goal = r.digest := congrArg Expected.goal eq
  simp [identityOf,read,direct,id,b,h,guard]

theorem ordered (ok : Each (Certified k base) gs rs) :
    (rs.map Receipt.bytes).mapM identityOf = some (sequenceOf base gs rs) := by
  induction ok with
  | nil => rfl
  | cons head _ ih =>
    simp only [List.map_cons,List.mapM_cons,head.read,ih,bind,Option.bind_some]
    rfl

theorem names (ok : Each (Certified k base) gs rs) :
    (rs.map Receipt.bytes).map (fun raw => (identityOf raw).map Prod.fst) =
      (gs.map Goal.id).map some := by
  induction ok with
  | nil => rfl
  | cons head _ ih =>
    simp only [List.map_cons,head.read,Option.map_some,ih]

theorem distinct (ok : Each (Certified k base) gs rs) (unique : (gs.map Goal.id).Nodup) :
    (rs.map Receipt.bytes).Nodup := by
  induction ok with
  | nil => exact List.nodup_nil
  | @cons first r rest rs head tail ih =>
    simp only [List.map_cons,List.nodup_cons] at unique ⊢
    refine ⟨?_,ih unique.2⟩
    intro mem
    have found := List.mem_map_of_mem (f := fun raw => (identityOf raw).map Prod.fst) mem
    simp only [names tail,head.read,Option.map_some] at found
    obtain ⟨id,hit,h⟩ := List.mem_map.mp found
    exact unique.1 ((Option.some.inj h) ▸ hit)

theorem position (ok : Each (Certified k base) gs rs) (i : Nat)
    (atGoal : gs[i]? = some g) (atReceipt : rs[i]? = some r) : Certified k base g r := by
  induction ok generalizing i with
  | nil => simp at atGoal
  | cons head _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at atGoal atReceipt
      subst_vars
      exact head
    | succ j => exact ih j (by simpa using atGoal) (by simpa using atReceipt)

theorem reused {g' : Goal} {r' : Receipt} {base' : Bytes} {k' : DirectAffineGoal.Kernel}
    (a : Certified k base g r) (b : Certified k' base' g' r') (same : r.bytes = r'.bytes) :
    g.id = g'.id ∧ base = base' ∧ r.digest = r'.digest := by
  have h := a.read
  rw [same,b.read] at h
  exact Prod.mk.inj (Option.some.inj h.symm) |>.imp_right Prod.mk.inj

variable {ds q : Schema.Program} {bytes : CoreBytes.Bytes} {inv : Inventory}
  {rank : Calls.Rank} {n i : Nat} {f : Schema.Func} {b : Body} {args : List Int}

/-- A release consumes exactly as many payloads as it has goals. -/
theorem ledger (fmt : formatted inv = true)
    (ok : Each (Certified k base) inv.goals rs) :
    inv.goals.length = rs.length ∧ (rs.map Receipt.bytes).Nodup ∧
      (rs.map Receipt.bytes).mapM identityOf = some (sequenceOf base inv.goals rs) := by
  simp only [formatted,Bool.and_eq_true,decide_eq_true_eq] at fmt
  exact ⟨ok.length,distinct ok fmt.1.1.2,ordered ok⟩

theorem recursive (read : CoreBytes.Projected bytes Schema.decode ds)
    (accepted : Calls.Rec.accepts ds rank n inv = true)
    (ok : Each (Certified k base) inv.goals rs)
    (observed : CoreBytes.Projected bytes Schema.decode q)
    (index : 5 ≤ i) (nonentry : q.entry ≠ some i) (pos : q.fns[i]? = some f)
    (seen : body f = some b) (adm : Admitted f b args) :
    (rs.map Receipt.bytes).Nodup ∧
    ∃ t x, Calls.Answer f b args t x ∧ ∀ out, Calls.Rec.Runs q i args out ↔ out = (t,x) := by
  exact ⟨(ledger (Bool.and_eq_true _ _ |>.mp accepted).2 ok).2.1,
    Calls.Rec.semantic read accepted (all_valid ok) observed index nonentry pos seen adm⟩

theorem loops {code : List Loop.Segment} (read : CoreBytes.Projected bytes Schema.decode ds)
    (accepted : Loop.accepts ds n inv = true)
    (ok : Each (Certified k base) inv.goals rs)
    (observed : CoreBytes.Projected bytes Schema.decode q)
    (index : 5 ≤ i) (nonentry : q.entry ≠ some i) (pos : q.fns[i]? = some f)
    (seen : body f = some b) (parsed : b.stmts.mapM (Loop.parse f) = some code)
    (adm : Admitted f b args) :
    (rs.map Receipt.bytes).Nodup ∧
    ∃ t x, b.ret.fits x ∧ TrueAt t (some x) b.post ∧ Frame f t ∧ Preserves f (initial args) t ∧
      ∀ u y, Loop.Runs f b code args u y ↔ u = t ∧ y = x := by
  exact ⟨(ledger (Bool.and_eq_true _ _ |>.mp accepted).2 ok).2.1,
    Loop.semantic read accepted (all_valid ok) observed index nonentry pos seen parsed adm⟩

#print axioms Certified.read
#print axioms ordered
#print axioms names
#print axioms distinct
#print axioms position
#print axioms reused
#print axioms ledger
#print axioms recursive
#print axioms loops
end Makoto.S1.CoreVC.Native
