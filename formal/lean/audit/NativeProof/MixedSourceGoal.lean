import audit.NativeProof.MixedRawGoal
import audit.NativeProof.MixedDeclarations
import audit.NativeProof.MixedVisitLimits

namespace NativeProof.MixedGoal
open RawGround MixedDeclarations DirectAffineGoal

/-- Start at the declarations, claim and assumptions presented to the direct
rule. The declaration pass determines both the bound table and the dense row
width. Only used coordinates are carried to replay. -/
def prepareSource (ds : List Decl) (claim : Raw) (ps : List Raw) (depth : Nat)
    (cuts : Scheduler.Cuts) (hints : Scheduler.Hints) (fuel : Nat) := do
  let bound ← MixedDeclarations.initialize ds ps.length
  if MixedVisitLimits.eligible claim ps then
    fromRaw ds.length maxVars depth bound claim ps cuts hints fuel
  else none

private def byPosition (ds : List Decl) (id : Nat) : Option (Nat × BinderRead.Kind) :=
  (ds.zipIdx.find? (fun entry => entry.1.1 == id)).map (fun entry => (entry.2,entry.1.2))

/-- A lexical source environment obtained directly from declaration order.
It is independent of allocation, graph construction and certificate bytes. -/
def sourceEnv (ds : List Decl) (rho : Nat → BinderRead.Source α) :=
  MixedScalarRaw.environment (byPosition ds) rho

private theorem sameTable (ds : List Decl) (h : Nat) (table : MixedDeclarations.Table)
    (built : MixedDeclarations.initialize ds h = some table) : byPosition ds = table := by
  funext id
  cases found : ds.zipIdx.find? (fun entry => entry.1.1 == id) with
  | some pair =>
    obtain ⟨⟨i,t⟩,p⟩ := pair
    have eq : i = id := by simpa using List.find?_some found
    subst i
    have seen := List.mk_mem_zipIdx_iff_getElem?.mp (List.mem_of_find?_eq_some found)
    simp [byPosition,found,(position built).2 seen]
  | none =>
    simp only [byPosition,found,Option.map_none]
    cases hit : table id with
    | none => rfl
    | some pair =>
      obtain ⟨p,t⟩ := pair
      have mem := List.mk_mem_zipIdx_iff_getElem?.mpr ((position built).1 hit)
      have impossible := (List.find?_eq_none.mp found) ((id,t),p) mem
      simp at impossible

theorem sourceEnv_initialized (ds : List Decl) (h : Nat) (table : MixedDeclarations.Table)
    (built : MixedDeclarations.initialize ds h = some table) (rho : Nat → BinderRead.Source α) :
    sourceEnv ds rho = MixedScalarRaw.environment table rho := by
  rw [sourceEnv, sameTable ds h table built]

/-- For arbitrary declarations, raw terms and a well-typed source assignment,
accepted evidence for all these matrices entails the original Ukehi claim.
Duplicate declarations, unsupported terms and incomplete runs cannot supply
the successful translation required here. -/
theorem checked_source (ds : List Decl) (claim : Raw) (ps : List Raw) (depth : Nat)
    (cuts : Scheduler.Cuts) (hints : Scheduler.Hints) (fuel w : Nat) (rows : Branches)
    (ran : prepareSource ds claim ps depth cuts hints fuel = some (w,rows))
    (k : Kernel) (accepted : Accepted k w rows)
    (rho : Nat → BinderRead.Source α) (typed : MixedDeclarations.Typed ds rho)
    (holds : ∀ p ∈ ps, DirectFormula.original depth p (sourceEnv ds rho) = some (.p true)) :
    DirectFormula.original depth claim (sourceEnv ds rho) = some (.p true) := by
  cases built : MixedDeclarations.initialize ds ps.length with
  | none => simp [prepareSource,built] at ran
  | some table =>
    have within : MixedVisitLimits.eligible claim ps = true := by
      cases h : MixedVisitLimits.eligible claim ps <;> simp_all [prepareSource]
    simp only [sourceEnv,sameTable ds ps.length table built] at holds ⊢
    exact source_goal ds.length maxVars depth table claim ps cuts hints fuel w rows
      (by simpa [prepareSource,built,within] using ran) k accepted rho (declarations built typed) holds

end NativeProof.MixedGoal
