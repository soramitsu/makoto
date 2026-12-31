import HostTypedGroupAgreement

/-! Require witnesses in the original Fit relation for every public
    and internal binder list. The check makes no assertion that
    hypotheses on an unreachable branch can be jointly satisfied. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Schema Raw Full Raw.Full.Goal
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage (Drivers)
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open Ukehi
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

namespace Generated.Groups
variable {p : Schema.Program} {t : Packet} {bs : List UInt8} {u : Ranked.LexRank.Groups.Scheme}
    {ids : List Nat} {drivers : Drivers} {M N : Meaning} {d : Nat} {c : Claim}
    {xs : List Var}

def names : Claim → List Var
  | .obligation g => g.binders
  | .example _ => []

def available (p : Schema.Program) (d : Nat) (xs : List Var) :=
  xs.all fun v => (Goal.zero p d v.ty).isSome

def audit (p : Schema.Program) (t : Packet) (d : Nat) :=
  (published t).all (confined p) &&
    (published t).all (fun c => available p d (names c)) &&
    (extra t).all (fun g => available p d g.binders)

def inspect (bs : List UInt8) (u : Ranked.LexRank.Groups.Scheme) (d : Nat) :
    Option (Schema.Program × Packet × List Nat) := do
  let (p,t,ids) ← check bs u
  guard (audit p t d)
  return (p,t,ids)

def NonemptyContext (p : Schema.Program) (xs : List Var) :=
  ∃ ρ : Valuation, ∀ v ∈ xs, Fit p false v.ty (ρ v.name)

theorem inhabited (ok : available p d xs = true) : NonemptyContext p xs := by
  letI : Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
  let valuation : Valuation := fun
    | .bound _ => .unit
    | .free _ ty => (Goal.zero p d ty).getD .unit
  refine ⟨valuation,fun x mem => ?_⟩
  obtain ⟨a,found⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp ok x mem)
  simpa only [valuation,Var.name,found,Option.getD_some] using zeroFit found

theorem inspected : inspect bs u d = some (p,t,ids) ↔
    check bs u = some (p,t,ids) ∧ audit p t d = true := by
  simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
    Static.guarded,Option.pure_def,Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨_,_,_,original,_,seen,rfl,rfl,rfl⟩
    exact ⟨original,seen⟩
  exact fun ⟨original,seen⟩ => ⟨_,_,_,original,(),seen,rfl,rfl,rfl⟩

theorem concrete (ok : inspect bs u d = some (p,t,ids)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ generate p = some t ∧
    Goal.Follows p (Ranked.LexRank.Groups.model p u) ∧
    (∀ c ∈ published t, NonemptyContext p (names c)) ∧
    (∀ g ∈ extra t, NonemptyContext p g.binders) ∧
    (AllGoals p t ↔ Proven p t (Ranked.LexRank.Groups.model p u)) := by
  obtain ⟨pass,witness⟩ := inspected.mp ok
  obtain ⟨same,gen,existsModel,_⟩ := source pass
  simp only [audit,Bool.and_eq_true] at witness
  obtain ⟨⟨refs,pub⟩,internal⟩ := witness
  exact ⟨same,gen,existsModel,fun _ mem => inhabited (List.all_eq_true.mp pub _ mem),
    fun _ mem => inhabited (List.all_eq_true.mp internal _ mem),
    single (accepted.mp pass).2.1 refs⟩

theorem enough (ok : inspect bs u d = some (p,t,[]))
    (proof : Proven p t (Ranked.LexRank.Groups.model p u)) (drivers : Drivers) :
    AllGoals p t ∧ Coverage.Transcript.Certified bs p drivers := by
  have goals := (concrete ok).2.2.2.2.2.mpr proof
  exact ⟨goals,correct (inspected.mp ok).1 goals drivers⟩

#print axioms inhabited
#print axioms inspected
#print axioms concrete
#print axioms enough
end Generated.Groups
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan
