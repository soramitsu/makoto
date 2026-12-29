import DataCallScanTable

/-! Keep each obligation's caller as well as its statement site. An
    empty list succeeds only when every required call translation
    succeeded and returned no logical preconditions. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

namespace Scan

def issued (a : Site) : List (Nat × Obligation) :=
  (questions a).map (fun q => (a.caller,q))

def goals (p : Program) : Option (List (Nat × Obligation)) := do
  let sites ← scan p
  return sites.flatMap issued

def All [Meaning] (p : Program) : Prop :=
  ∃ qs, goals p = some qs ∧ ∀ pair ∈ qs, pair.2.Valid p

variable [Meaning] {p : Program} {sites : List Site}

theorem all_iff (ran : scan p = some sites) :
    All p ↔ ∀ a ∈ sites, ∀ q ∈ questions a, q.Valid p := by
  simp only [All,goals,ran,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
    Option.some.injEq]
  constructor
  · rintro ⟨_,rfl,every⟩ a mem q hit
    exact every (a.caller,q) (List.mem_flatMap.mpr
      ⟨a,mem,List.mem_map.mpr ⟨q,hit,rfl⟩⟩)
  · intro every
    refine ⟨_,rfl,?_⟩
    intro pair hit
    obtain ⟨a,mem,pairHit⟩ := List.mem_flatMap.mp hit
    obtain ⟨q,qHit,rfl⟩ := List.mem_map.mp pairHit
    exact every a mem q qHit

theorem checked (decl : declarations p) (all : All p) :
    ∃ sites, scan p = some sites ∧ ∀ a ∈ sites, Checked a p := by
  cases ran : scan p with
  | none =>
    obtain ⟨_,go,_⟩ := all
    simp [goals,ran] at go
  | some sites =>
    exact ⟨_,rfl,fun a hit => correct decl ran hit ((all_iff ran).mp all a hit)⟩

#print axioms all_iff
#print axioms checked
end Scan
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView
