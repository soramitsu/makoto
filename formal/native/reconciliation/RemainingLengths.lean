import RemainingLegal
namespace NiuePay.RemainingLengths
open InnerLengths RemainingLegal InnerChain
open RemainingEffect RemainingSpecial
open InnerHandlers InnerRealized
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
noncomputable section

def field (s : OperandCorpus.Program) (n : Nat) : Int :=
  match s.2[n]? with
  | some (.base (.constant x _) _) => x
  | _ => -1

abbrev Dimensions := Nat × Int × Int

def describe (t : SiteProof) : Dimensions :=
  (t.row.number.val,field t.row.program 0,field t.row.program 2)

def arms : Int × Arm → List Dimensions
  | (n,.direct i) => [(696+i,n,-1)]
  | (w,.nested cases _) => cases.map fun c => (3999+c.2,c.1,w)

theorem table : sites.map describe = sail0.rows.flatMap arms ++ sail3.rows.flatMap arms := by rfl

theorem addresses :
    RemainingSpecial.targets.all (fun b => match b.target.source with
      | .rotate => b.program == 3999+b.localIndex
      | .duplicateQ => b.program == 696+b.localIndex
      | _ => false) = true := by decide +kernel

theorem member {α : Type} (n : Int) (ls : List (Int × α)) (x : α)
    (found : choose false n ls = some x) : (n,x) ∈ ls := by
  rw [← chain] at found
  change compiled n ls = some x at found
  induction ls with
  | nil => contradiction
  | cons p rest ih =>
    rcases p with ⟨v,h⟩
    rw [compiled] at found
    split at found
    · exact List.mem_cons_of_mem _ (ih found)
    · rename_i eq
      simp at eq
      subst v
      cases found
      simp

theorem resolved (t : Tree) (n m : Int) (i : Nat)
    (h : InnerLengths.run false t n m = .call i) :
    (n,.direct i) ∈ t.rows ∨ (3999+i,m,n) ∈ t.rows.flatMap arms := by
  unfold InnerLengths.run at h
  cases test : choose false n t.rows with
  | none => cases e : t.default <;> simp [test,e,miss] at h
  | some a =>
    have m1 := member _ _ _ test
    rw [test] at h
    cases a with
    | direct j =>
      simp only [Exit.call.injEq] at h
      exact .inl (h ▸ m1)
    | nested rows d =>
      cases pick : choose false m rows with
      | none => cases d <;> simp [pick,miss] at h
      | some j =>
        simp only [pick,Exit.call.injEq] at h
        subst j
        exact .inr (List.mem_flatMap.mpr ⟨_,m1,List.mem_map.mpr ⟨_,member _ _ _ pick,rfl⟩⟩)

theorem program (s : OperandSites.Site) (n w : Int)
    (known : (s.index.val,n,w) ∈ sites.map describe) :
    field s.program 0 = n ∧ field s.program 2 = w := by
  obtain ⟨q,_,h⟩ := List.mem_map.mp known
  simp only [describe,Prod.mk.injEq] at h
  have pos : q.row.number = s.index := Fin.ext h.1
  have eq : s.program = q.row.program := by
    have out := q.row.same
    rw [pos] at out
    exact out
  rw [eq]
  exact h.2

variable {α : Type}

theorem xar (a : Environment α) (s t : InnerPaths.Store (World α)) (i : Nat)
    (hit : InnerEntry.run a rotationID s true = (t,.out (.call i)))
    (b : Binding) (atSite : bindings[(decoder rotationID).offset+i]? = some (some b))
    (op : b.target.source = .rotate) (lt : i < (decoder rotationID).count) :
    let p := (InnerJoin.lookup (decoder rotationID) ⟨i,lt⟩).program
    let f := InnerLengths.frame (input a)
    field p 0 = (current (input a) false false).2 ∧ field p 2 = width f ∧
    0 < RemainingComputed.angle f ∧ RemainingComputed.angle f ≤ field p 2 := by
  obtain ⟨_,lo,hi,_,run⟩ := xarHit a s t i hit
  have here : b ∈ RemainingSpecial.targets := by
    apply List.mem_filter.mpr
    exact ⟨List.mem_filterMap.mpr ⟨_,List.mem_of_getElem? atSite,rfl⟩,
      by simp [RemainingRanges.ordinary,op]⟩
  have idx := List.all_eq_true.mp addresses b here
  have mem : decoder rotationID ∈ InnerJoin.inventory := List.get_mem _ _
  have label := InnerJoin.coordinate _ InnerJoin.packed _ mem ⟨i,lt⟩
  have ordinal : b.localIndex = i := (RemainingEffect.names _ _ atSite _ label).2.1
  have eq : b.program = 3999+i := by simpa [op,ordinal] using idx
  have flags := (RemainingEffect.site _ ⟨i,lt⟩ b atSite).1
  rcases resolved _ _ _ _ run with bad | good
  · simp [sail3] at bad
  · have h := program (InnerJoin.lookup (decoder rotationID) ⟨i,lt⟩)
      (current (input a) false false).2 (width (InnerLengths.frame (input a)))
      (by rw [← flags,eq,table]; exact List.mem_append_right _ good)
    exact ⟨h.1,h.2,lo,by rw [h.2]; exact hi⟩

theorem dup (a : Environment α) (s t : InnerPaths.Store (World α)) (i : Nat)
    (hit : InnerEntry.run a duplicateID s true = (t,.out (.call i)))
    (b : Binding) (atSite : bindings[(decoder duplicateID).offset+i]? = some (some b))
    (op : b.target.source = .duplicateQ) (lt : i < (decoder duplicateID).count) :
    let p := (InnerJoin.lookup (decoder duplicateID) ⟨i,lt⟩).program
    field p 0 = (current (input a) false false).2 := by
  have run : InnerLengths.run false sail0 (current (input a) false false).2 0 = .call i :=
    (InnerEntry.selected_path _ _ _ _ _ hit).2
  have here : b ∈ RemainingSpecial.targets := by
    apply List.mem_filter.mpr
    exact ⟨List.mem_filterMap.mpr ⟨_,List.mem_of_getElem? atSite,rfl⟩,
      by simp [RemainingRanges.ordinary,op]⟩
  have idx := List.all_eq_true.mp addresses b here
  have mem : decoder duplicateID ∈ InnerJoin.inventory := List.get_mem _ _
  have label := InnerJoin.coordinate _ InnerJoin.packed _ mem ⟨i,lt⟩
  have ordinal : b.localIndex = i := (RemainingEffect.names _ _ atSite _ label).2.1
  have eq : b.program = 696+i := by simpa [op,ordinal] using idx
  have flags := (RemainingEffect.site _ ⟨i,lt⟩ b atSite).1
  rcases resolved _ _ _ _ run with direct | bad
  · have good : (696+i,(current (input a) false false).2,-1) ∈ sail0.rows.flatMap arms :=
      List.mem_flatMap.mpr ⟨_,direct,by simp [arms]⟩
    have h := program (InnerJoin.lookup (decoder duplicateID) ⟨i,lt⟩)
      (current (input a) false false).2 (-1)
      (by rw [← flags,eq,table]; exact List.mem_append_left _ good)
    exact h.1
  · simp [sail0,arms] at bad

#print axioms table
#print axioms addresses
#print axioms member
#print axioms resolved
#print axioms program
#print axioms xar
#print axioms dup
end
end NiuePay.RemainingLengths
