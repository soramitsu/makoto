import audit.NativeProof.MixedScalar
import audit.NativeProof.SparseGoalColumns
import audit.NativeProof.ZeroPadding
import audit.NativeProof.DirectAffineGoal

namespace NativeProof.MixedGoal
open BinderRead BinderTrace MixedLogic MixedScalar TranslateRoots DirectAffineGoal

abbrev Formula := MixedScalar.Term .prop
abbrev Premise := Formula × Nat

/-- Visit the original assumptions in order using the exact state returned by the claim. -/
def premises (bound : MixedInteger.Decls) (cap : Nat) :
    List Formula → BinderRead.State → Option (BinderRead.State × List Premise)
  | [], s => some (s,[])
  | p :: ps, s => do
    let (mid,i) ← MixedScalar.run bound cap p s
    let (out, rest) ← premises bound cap ps mid
    return (out,(p,i)::rest)

theorem visited (bound : MixedInteger.Decls) (cap : Nat) (rho : Nat → Source α)
    (decl : Declarations bound n rho) (ps : List Formula) (s out : BinderRead.State)
    (roots : List Premise) (inv : Invariant n cap rho s) (ok : premises bound cap ps s = some (out,roots)) :
    Invariant n cap rho out ∧ Advance s out ∧ roots.map Prod.fst = ps ∧
    ∀ t ∈ roots, ValueAt out rho t.2 (MixedScalar.source bound rho t.1) := by
  induction ps generalizing s out roots with
  | nil =>
    cases ok
    exact ⟨inv,Advance.refl _,rfl,by simp⟩
  | cons p ps ih =>
    cases first : MixedScalar.run bound cap p s with
    | none => simp [premises, first] at ok
    | some pair =>
      obtain ⟨mid,i⟩ := pair
      cases rest : premises bound cap ps mid with
      | none => simp [premises,first,rest] at ok
      | some pair =>
        obtain ⟨last,more⟩ := pair
        obtain ⟨rfl,rfl⟩ : last = out ∧ (p,i)::more = roots := by simpa [premises,first,rest] using ok
        have head := run_sound bound cap rho decl p s mid i inv first
        obtain ⟨valid,growth,order,all⟩ := ih mid last more head.invariant rest
        refine ⟨valid,head.advance.trans growth,by simp [order],?_⟩
        intro t mem
        rcases List.mem_cons.mp mem with rfl | later
        · exact growth.lift head.valueAt
        · exact all t later

def hypotheses (holds : Formula → Prop) (ps : List Premise) : List Hyp :=
  ps.map (fun (p,i) => (holds p,.accepted i))

private theorem erase (holds : Formula → Prop) (ps : List Premise) :
    collect (hypotheses holds ps) = collect (hypotheses (fun _ => True) ps) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [hypotheses,List.map_cons,collect] at *
    rw [ih]

/-- Successful translation of the source claim and its supported assumptions
determines the graph, binder layout, root IDs, sparse column order and matrices.
Every source assignment satisfying the assumptions then satisfies the claim
when the embedded Makoto checker accepts all the resulting matrices. -/
theorem checked (n cap : Nat) (bound : MixedInteger.Decls) (claim : Formula) (ps : List Formula)
    (mid out : BinderRead.State) (i : Nat) (rs : List Premise)
    (first : MixedScalar.run bound cap claim (initial n cap) = some (mid,i))
    (rest : premises bound cap ps mid = some (out,rs))
    (cuts : Scheduler.Cuts) (hints : Scheduler.Hints) (fuel : Nat) (rows : Branches)
    (done : Scheduler.lower (StructuralProjection.graphMap Prefix.rowOf out.arena.nodes) (.accepted i)
      (hypotheses (fun _ => True) rs) (out.lengths.map (fun j => (j,0))) cuts hints (min n cap) fuel
      (SparseGoal.projectedColumns out) = .complete rows)
    (k : Kernel) (accepted : Accepted k (SparseGoal.projectedColumns out).length rows)
    (rho : Nat → Source α) (decl : Declarations bound n rho)
    (holds : ∀ p ∈ ps, MixedScalar.source bound rho p = some true) :
    MixedScalar.source bound rho claim = some true := by
  have claimRoot := run_sound bound cap rho decl claim _ mid i (empty_valid ..) first
  obtain ⟨inv,growth,order,rootMeaning⟩ := visited bound cap rho decl ps mid out rs claimRoot.invariant rest
  let size := min n cap
  let tail := List.replicate (size-out.used.length) (0 : Int)
  let xs := words out rho tail
  have fits := inv.bound_count
  have count : xs.length = size := by
    simp only [xs,words,tail,List.length_append,List.length_map,List.length_replicate,size]
    omega
  have coordinates : (List.range' 1 size).map (SparseGoal.storage xs) = xs :=
    count ▸ SparseGoal.original_columns xs
  obtain ⟨m,truth⟩ := realizable (fun r => decide (0 ≤ value (Prefix.rowOf r) xs))
    out.arena.nodes inv.arena.backwards
  have claimMeaning := growth.lift claimRoot.valueAt tail m truth
  let premise := fun (p : Formula) => MixedScalar.source bound rho p = some true
  apply Scheduler.checked_padded _ (.accepted i) _ (hypotheses premise rs) (out.lengths.map (fun j => (j,0))) cuts hints size fuel
    (SparseGoal.projectedColumns out) (StorageColumns.kept out.used.length) (SparseGoal.storage xs) m rows
  · rw [coordinates]
    exact MixedGraph.project_valid Prefix.rowOf _ truth
  · change m i = true ↔ MixedScalar.source bound rho claim = some true
    rw [claimMeaning]
    simp
  · intro h mem
    obtain ⟨⟨p,j⟩,inRoots,rfl⟩ := List.mem_map.mp mem
    change premise p → m j = true
    intro hp
    exact Option.some.inj ((rootMeaning (p,j) inRoots tail m truth).symm.trans hp)
  · intro h mem
    obtain ⟨⟨p,j⟩,inRoots,rfl⟩ := List.mem_map.mp mem
    apply holds
    rw [←order]
    exact List.mem_map.mpr ⟨(p,j),inRoots,rfl⟩
  · intro l mem
    obtain ⟨j,inLengths,rfl⟩ := List.mem_map.mp mem
    exact inv.lengths j inLengths tail m truth
  · exact SparseGoal.slot_order out _ fits
  · intro j _ skipped
    have past : out.used.length < j := by simpa [StorageColumns.kept] using skipped
    apply ZeroPadding.beyond_padding
    simpa using past
  · simpa only [Scheduler.lower,assemble,erase] using done
  · exact accepted_refutes k _ _ (by simpa using accepted)

/-- The complete supported-premise path exposes only the number of named
columns and its final matrices to the certificate verifier. -/
def translate (n cap : Nat) (bound : MixedInteger.Decls) (claim : Formula) (ps : List Formula)
    (cuts : Scheduler.Cuts) (hints : Scheduler.Hints) (fuel : Nat) : Option (Nat × Branches) := do
  let (mid,i) ← MixedScalar.run bound cap claim (initial n cap)
  let (out,rs) ← premises bound cap ps mid
  let cols := SparseGoal.projectedColumns out
  let .complete rows := Scheduler.lower (StructuralProjection.graphMap Prefix.rowOf out.arena.nodes) (.accepted i)
      (hypotheses (fun _ => True) rs) (out.lengths.map (fun j => (j,0))) cuts hints (min n cap) fuel cols | none
  return (cols.length,rows)

theorem certified (n cap : Nat) (bound : MixedInteger.Decls) (claim : Formula) (ps : List Formula)
    (cuts : Scheduler.Cuts) (hints : Scheduler.Hints) (fuel w : Nat) (rows : Branches)
    (ran : translate n cap bound claim ps cuts hints fuel = some (w,rows))
    (k : Kernel) (accepted : Accepted k w rows)
    (rho : Nat → Source α) (decl : Declarations bound n rho)
    (holds : ∀ p ∈ ps, MixedScalar.source bound rho p = some true) :
    MixedScalar.source bound rho claim = some true := by
  cases first : MixedScalar.run bound cap claim (initial n cap) with
  | none => simp [translate,first] at ran
  | some pair =>
    obtain ⟨mid,i⟩ := pair
    cases rest : premises bound cap ps mid with
    | none => simp [translate,first,rest] at ran
    | some pair =>
      obtain ⟨out,rs⟩ := pair
      cases done : Scheduler.lower (StructuralProjection.graphMap Prefix.rowOf out.arena.nodes) (.accepted i)
        (hypotheses (fun _ => True) rs) (out.lengths.map (fun j => (j,0))) cuts hints (min n cap) fuel
        (SparseGoal.projectedColumns out) <;> simp [translate,first,rest,done] at ran
      obtain ⟨rfl,rfl⟩ := ran
      exact checked n cap bound claim ps mid out i rs first rest cuts hints fuel _ done k accepted rho decl holds

end NativeProof.MixedGoal
