import HostMixedOrdered

/-! Number drafts in the order of the generated rows. Compare
    crates/ukehi/src/enumerate.rs, enumerate_validated_with, after
    the stable key sort. The counter restarts per item, then counts
    occurrences of the same displayed class at the same site. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Ukehi
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192

structure Label where
  kind : String
  item : String
  id : String
  cls : String
  deriving DecidableEq, Repr

inductive Claim where
  | obligation (g : Obligation)
  | example (t : Term)

def Claim.valid [Meaning] (p : Schema.Program) : Claim → Prop
  | .obligation g => g.Valid p
  | .example t => ∀ ρ, t.holds p ρ

abbrev Key := Option Nat × String
abbrev Draft := Key × Claim
abbrev Line := Label × Claim

def label (kind owner : String) (seen : List Key) (key : Key) : Label :=
  let place := match key.1 with | none => "d" | some i => s!"s{i}"
  ⟨kind,owner,s!"{owner}#{place}.{key.2}.{seen.count key + 1}",key.2⟩

def number (kind owner : String) : List Key → List Draft → List Line
  | _,[] => []
  | seen,(k,g)::ds => (label kind owner seen k,g) :: number kind owner (k::seen) ds

theorem numberAt (kind owner : String) (seen : List Key) (ds : List Draft)
    {n : Nat} {d : Draft} (found : ds[n]? = some d) :
    (number kind owner seen ds)[n]? =
      some (label kind owner (((ds.take n).map Prod.fst).reverse ++ seen) d.1,d.2) := by
  induction ds generalizing n seen with
  | nil => simp at found
  | cons a ds ih =>
    obtain ⟨k,g⟩ := a
    cases n with
    | zero =>
      cases Option.some.inj found
      simp [number]
    | succ j => simpa [number] using ih (k::seen) (n := j) found

theorem numberClaims (kind owner : String) (seen : List Key) (ds : List Draft) :
    (number kind owner seen ds).map Prod.snd = ds.map Prod.snd := by
  induction ds generalizing seen with
  | nil => rfl
  | cons a ds ih =>
    obtain ⟨k,g⟩ := a
    simp [number,ih]

def name (q : QName) := s!"{q.modName}::{q.name}"

def emit (kind : String) (owners : List String) (rows : List (List Draft)) :=
  (owners.zip rows).flatMap fun r => number kind r.1 [] r.2

theorem emitClaims (kind : String) {owners : List String} {rows : List (List Draft)}
    (exactSize : rows.length = owners.length) :
    (emit kind owners rows).map Prod.snd = rows.flatMap (·.map Prod.snd) := by
  induction rows generalizing owners with
  | nil => simp [emit]
  | cons ds rows ih =>
    cases owners with
    | nil => simp at exactSize
    | cons owner owners =>
      simp only [List.length_cons,Nat.succ.injEq] at exactSize
      change ((number kind owner [] ds ++ emit kind owners rows).map Prod.snd) = _
      rw [List.map_append,numberClaims,ih exactSize,List.flatMap_cons]

#print axioms numberAt
#print axioms numberClaims
#print axioms emitClaims
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Ukehi
