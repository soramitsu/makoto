import ArgumentRows

namespace NiuePay.EffectArgumentIndex
open EffectArguments ArgumentRows OperandPlan OperandCorpus
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
noncomputable section

def position {α : Type} (pages : List (List α)) (n page : Nat) :=
  pages[n / page]?.bind fun xs => xs[n % page]?

def origin (q : Claim) :=
  (position sitePages q.site 96).map fun x => (x.2,x.1.2)

def row (q : Claim) :=
  (position programPages q.program 64).bind fun x =>
    x.1.2[q.position]?.map fun f => (x.2,f)

theorem indexed : sitePages.flatten = OrderedSites.rows.zipIdx := by rfl
theorem numbered : programPages.flatten = programs.zipIdx := by rfl

theorem references : claims.map origin =
    claims.map (fun q => some (q.site,q.program)) := by rfl

theorem formulas : claims.map row =
    claims.map (fun q => some (q.program,q.proof.f)) := by rfl

theorem located (q : Claim) (mem : q ∈ claims) :
    ∃ g, OrderedSites.rows[q.site]? = some (g,q.program) := by
  have eq := List.map_inj_left.mp references q mem
  unfold origin at eq
  cases h : position sitePages q.site 96 with
  | none => simp [h] at eq
  | some r =>
    rcases r with ⟨⟨g,index⟩,number⟩
    simp only [h,Option.map_some,Option.some.injEq,Prod.mk.injEq] at eq
    have here := InnerCoverage.lookupPage h
    rw [indexed] at here
    have found : OrderedSites.rows[number]? = some (g,index) :=
      List.mem_zipIdx_iff_getElem?.mp here
    exact ⟨g,by rwa [← eq.1,← eq.2]⟩

theorem formula (q : Claim) (mem : q ∈ claims) :
    ∃ p, programs[q.program]? = some p ∧ p.2[q.position]? = some q.proof.f := by
  have eq := List.map_inj_left.mp formulas q mem
  unfold row at eq
  cases h : position programPages q.program 64 with
  | none => simp [h] at eq
  | some r =>
    rcases r with ⟨p,number⟩
    simp only [h,Option.bind_some] at eq
    have here := InnerCoverage.lookupPage h
    rw [numbered] at here
    have found : programs[number]? = some p := List.mem_zipIdx_iff_getElem?.mp here
    cases hh : p.2[q.position]? with
    | none => simp [hh] at eq
    | some f =>
      simp only [hh,Option.map_some,Option.some.injEq,Prod.mk.injEq] at eq
      exact ⟨p,by rwa [← eq.1],by rwa [← eq.2]⟩

#print axioms indexed
#print axioms numbered
#print axioms references
#print axioms formulas
#print axioms located
#print axioms formula
end
end NiuePay.EffectArgumentIndex
