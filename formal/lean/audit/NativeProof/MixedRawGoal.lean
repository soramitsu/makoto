import audit.NativeProof.MixedGoal
import audit.NativeProof.MixedParser

namespace NativeProof.MixedGoal
open BinderRead BinderTrace MixedScalarRaw DirectAffineGoal DirectFormula

/-- Acceptance of the actual sparse matrices proves the embedded raw Ukehi
claim for every declaration-respecting assignment satisfying its original
lexically scoped raw premises. Translation and evidence are independent of
the assignment. -/
theorem original_certified (n cap : Nat) (bound : MixedInteger.Decls) (claim : Formula)
    (ps : List Formula) (depth : Nat) (admitClaim : admitted depth bound claim = true)
    (admitHyps : ∀ p ∈ ps, admitted depth bound p = true)
    (cuts : Scheduler.Cuts) (hints : Scheduler.Hints) (fuel w : Nat) (rows : Branches)
    (ran : translate n cap bound claim ps cuts hints fuel = some (w,rows))
    (k : Kernel) (accepted : Accepted k w rows)
    (rho : Nat → Source α) (decl : Declarations bound n rho)
    (holds : ∀ p ∈ ps, original depth (raw p) (environment bound rho) = some (.p true)) :
    original depth (raw claim) (environment bound rho) = some (.p true) := by
  apply original_value depth bound rho claim true admitClaim
  cases first : MixedScalar.run bound cap claim (initial n cap) with
  | none => simp [translate,first] at ran
  | some pair =>
    obtain ⟨mid,i⟩ := pair
    cases rest : premises bound cap ps mid with
    | none => simp [translate,first,rest] at ran
    | some pair =>
      obtain ⟨out,rs⟩ := pair
      have cr := MixedScalar.run_sound bound cap rho decl claim _ mid i (empty_valid ..) first
      obtain ⟨inv,_,order,meanings⟩ := visited bound cap rho decl ps mid out rs cr.invariant rest
      obtain ⟨m,truth⟩ := realizable (fun r => decide (0 ≤ value (Prefix.rowOf r) (words out rho [])))
        out.arena.nodes inv.arena.backwards
      apply certified n cap bound claim ps cuts hints fuel w rows ran k accepted rho decl
      intro p mem
      have orig := mem
      rw [←order] at mem
      obtain ⟨⟨_,j⟩,inRoots,rfl⟩ := List.mem_map.mp mem
      have val := meanings (_,j) inRoots [] m truth
      have atRaw := original_value depth bound rho _ _ (admitHyps _ orig) val
      have yes := holds _ orig
      rw [yes] at atRaw
      have isTrue : m j = true := by simpa [ofSort] using atRaw.symm
      simpa [isTrue] using val

def parsePremises (depth : Nat) (bound : MixedInteger.Decls) (inputs : List RawGround.Raw) :=
  inputs.mapM (fun r => (MixedParser.formula depth bound r).map Subtype.val)

theorem inputs_exact (depth : Nat) (bound : MixedInteger.Decls) (inputs : List RawGround.Raw)
    (ps : List Formula) (ok : parsePremises depth bound inputs = some ps) :
    ps.map raw = inputs ∧ ∀ p ∈ ps, admitted depth bound p = true := by
  induction inputs generalizing ps with
  | nil => cases ok; simp
  | cons a rest ih =>
    cases head : MixedParser.formula depth bound a with
    | none => simp [parsePremises, List.mapM_cons,head] at ok
    | some p =>
      have step : (parsePremises depth bound rest).bind (fun more => some (p.val :: more)) = some ps := by
        simpa only [parsePremises,List.mapM_cons,head,Option.map_some,bind,Option.bind_some] using ok
      cases tail : parsePremises depth bound rest with
      | none => simp [tail] at step
      | some more =>
        have hp : ps = p.val :: more := by simpa [tail] using step.symm
        subst ps
        obtain ⟨order,all⟩ := ih more tail
        exact ⟨by simp [p.property.1,order],List.forall_mem_cons.mpr ⟨p.property.2,all⟩⟩

/-- Raw entry point for a complete claim and its original assumptions. -/
def fromRaw (n cap depth : Nat) (bound : MixedInteger.Decls) (claim : RawGround.Raw)
    (ps : List RawGround.Raw) (cuts : Scheduler.Cuts) (hints : Scheduler.Hints) (fuel : Nat) := do
  let p ← MixedParser.formula depth bound claim
  let ts ← parsePremises depth bound ps
  translate n cap bound p.val ts cuts hints fuel

theorem source_goal (n cap depth : Nat) (bound : MixedInteger.Decls) (claim : RawGround.Raw)
    (ps : List RawGround.Raw) (cuts : Scheduler.Cuts) (hints : Scheduler.Hints) (fuel w : Nat) (rows : Branches)
    (ran : fromRaw n cap depth bound claim ps cuts hints fuel = some (w,rows))
    (k : Kernel) (accepted : Accepted k w rows)
    (rho : Nat → Source α) (decl : Declarations bound n rho)
    (holds : ∀ h ∈ ps, original depth h (environment bound rho) = some (.p true)) :
    original depth claim (environment bound rho) = some (.p true) := by
  cases hp : MixedParser.formula depth bound claim with
  | none => simp [fromRaw,hp] at ran
  | some p =>
    cases hps : parsePremises depth bound ps with
    | none => simp [fromRaw,hp,hps] at ran
    | some ts =>
      obtain ⟨order,safe⟩ := inputs_exact depth bound ps ts hps
      rw [←p.property.1]
      apply original_certified n cap bound p.val ts depth p.property.2 safe cuts hints fuel w rows
        (by simpa [fromRaw,hp,hps] using ran) k accepted rho decl
      intro t included
      apply holds
      rw [←order]
      exact List.mem_map.mpr ⟨t,included,rfl⟩

end NativeProof.MixedGoal
