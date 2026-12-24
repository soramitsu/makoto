import CoreVCNativePublished

/-! File order is immaterial. A change of cardinality, a second name
for an existing key or a nonempty list of unresolved assumptions
prevents acceptance independently of the arithmetic checker. -/
namespace Makoto.S1.CoreVC.Native.Published
open Bridge NativeProof EvidenceReplay Windows Verify CoreJson
set_option autoImplicit false
set_option maxHeartbeats 3000000

variable {k k' : DirectAffineGoal.Kernel} {x y : Package} {files other : Files}

theorem lookup_perm (perm : files.Perm other) (uniq : (files.map Prod.fst).Nodup)
    (key : String) : files.lookup key = other.lookup key := by
  induction perm with
  | nil => rfl
  | cons pair _ ih =>
    simp only [List.map_cons,List.nodup_cons] at uniq
    cases pair
    simp only [List.lookup_cons,ih uniq.2]
  | swap a b _ =>
    rcases a with ⟨i,bs⟩
    rcases b with ⟨j,cs⟩
    simp only [List.map_cons,List.nodup_cons,List.mem_cons] at uniq
    by_cases first : key = i
    · have diff : i ≠ j := fun same => uniq.1 (.inl same.symm)
      have no : (i == j) = false := Bool.eq_false_iff.mpr (fun eq => diff (beq_iff_eq.mp eq))
      simp [List.lookup_cons,first,no]
    · have no : (key == i) = false := Bool.eq_false_iff.mpr (fun eq => first (beq_iff_eq.mp eq))
      simp [List.lookup_cons,no]
  | trans left _ ih₁ ih₂ =>
    exact (ih₁ uniq).trans (ih₂ ((left.map Prod.fst).nodup uniq))

theorem attach_perm (perm : files.Perm other) (uniq : (files.map Prod.fst).Nodup)
    (rows : List Row) : attach files rows = attach other rows := by
  induction rows with
  | nil => rfl
  | cons r rs ih => rw [attach,attach,lookup_perm perm uniq,ih]

theorem reordered (ok : check k x = true) (perm : x.files.Perm other) :
    check k { x with files := other } = true := by
  obtain ⟨doc,h,tree,p,gs,rs,r,d,t,s,g,a,e,f,⟨ids,uniq,keys⟩,yes⟩ := check_iff.mp ok
  refine check_iff.mpr ⟨doc,h,tree,p,gs,rs,r,d,t,s,g,?_,e,f,
    ⟨ids,uniq,keys.trans (perm.map Prod.fst)⟩,yes⟩
  exact (attach_perm perm (keys.nodup uniq) h.rows).symm.trans a

theorem file_order (perm : x.files.Perm other) :
    check k x = check k { x with files := other } := by
  apply Bool.eq_iff_iff.mpr
  exact ⟨fun ok => reordered ok perm,fun ok => reordered (x := {x with files := other}) ok perm.symm⟩

theorem counts (ok : check k x = true) :
    (x.files.map Prod.fst).Nodup ∧
    ∃ h, CoreBytes.Projected (packBytes x.ofuda) decode h ∧ h.rows.length = x.files.length := by
  obtain ⟨_,h,_,_,_,_,read,_,_,_,_,⟨_,uniq,perm⟩,_⟩ := sound ok
  exact ⟨perm.nodup uniq,h,(read h).mpr rfl,by simpa using perm.length_eq⟩

theorem changed_count (ok : check k x = true) (same : x.ofuda = y.ofuda)
    (diff : x.files.length ≠ y.files.length) : check k' y = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨h,a,len⟩ := (counts ok).2
  obtain ⟨h',b,len'⟩ := (counts yes).2
  rw [same] at a
  cases a.unique b
  exact diff (len.symm.trans len')

theorem duplicate (bad : ¬ (x.files.map Prod.fst).Nodup) : check k x = false :=
  Bool.eq_false_iff.mpr fun ok => bad (counts ok).1

theorem ledger (ok : check k x = true) :
    ∃ j, Verify.parse 256 x.ofuda = some j ∧ empty j "assumptions" = true ∧
      profile j = true ∧ balanced j x.files.length = true ∧
      ∃ js, entries j = some js ∧ js.length = x.files.length ∧
        ∀ obj ∈ js, empty obj "axioms" = true ∧ empty obj "depends_on" = true ∧
          text obj "status" = some "proved" := by
  obtain ⟨j,_,_,_,_,parsed,read,good,⟨js,ent,len,all⟩,_⟩ := sound ok
  obtain ⟨h,same,count⟩ := (counts ok).2
  cases (read h).mp same
  rw [count] at good len
  simp only [clean,Bool.and_eq_true] at good
  refine ⟨j,parsed,good.1.1.1.1.2,good.1.2,good.2,js,ent,len,?_⟩
  intro obj mem
  have clear := all obj mem
  simp only [cleanRow,Bool.and_eq_true,beq_iff_eq] at clear
  exact ⟨clear.1.1.2,clear.1.2,clear.2⟩

#print axioms file_order
#print axioms changed_count
#print axioms duplicate
#print axioms ledger
end Makoto.S1.CoreVC.Native.Published
