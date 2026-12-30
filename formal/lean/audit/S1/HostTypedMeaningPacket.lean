import HostTypedMeaningQuestions
import HostTypedCarrierPacket
import HostTypedMeaningWindows

/-! Inspect both visible claims and internal call laws from the same
    decoded source. The carrier theorem applies to the original variable
    names. A declaration with a sequence binder needs its own proof. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Bounded
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Ukehi Discharged

def inspect (p : Schema.Program) (r : Table) : Claim → Bool
  | .obligation g => question p r g
  | .example a => closed p r a

def check (bs : List UInt8) : Option (Schema.Program × Packet × Table) := do
  let (p,r) ← WindowsMeaning.check bs
  let t ← generate p
  guard (Carriers.audit p 64 t && (Carriers.rows t).all (inspect p r) &&
    (extra t).all (Laws.accepts p))
  return (p,t,r)

def Holds (p : Schema.Program) (r : Table) : Claim → Prop
  | .obligation g => ∀ ρ, Carriers.Admits p g.binders ρ →
      (∀ h ∈ g.hyps, @Term.holds (interpretation p r) p h ρ) →
      @Term.holds (interpretation p r) p g.claim ρ
  | .example a => ∀ ρ, @Term.holds (interpretation p r) p a ρ

def Exact (p : Schema.Program) (r : Table) (t : Packet) : Prop :=
  @Ordered (interpretation p r) p t ∧
  ∀ c ∈ Carriers.rows t, Carriers.Supplied p (Carriers.variables c) ∧ Holds p r c

variable {bs : List UInt8} {p : Schema.Program} {t : Packet} {r : Table} {c : Claim}

theorem inspected (ok : check bs = some (p,t,r)) :
    WindowsMeaning.check bs = some (p,r) ∧ generate p = some t ∧
    Carriers.audit p 64 t = true ∧
    (∀ a ∈ Carriers.rows t, inspect p r a = true) ∧
    (∀ g ∈ extra t, Laws.accepts p g = true) := by
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
    Static.guarded,Option.pure_def,Option.some.injEq,Prod.mk.injEq,
    Bool.and_eq_true,List.all_eq_true] at ok
  obtain ⟨_,_,input,_,made,_,⟨⟨audit,all⟩,laws⟩,rfl,rfl,rfl⟩ := ok
  exact ⟨input,made,audit,all,laws⟩

theorem carrierCheck (ok : check bs = some (p,t,r)) :
    Carriers.check bs 64 = some (p,t) := by
  obtain ⟨input,made,audit,_⟩ := inspected ok
  simp [Carriers.check,(WindowsMeaning.inspected input).1,made,audit]
  rfl

theorem atClaim (defs : accepts p r = true) (ok : inspect p r c = true)
    (proof : ∀ m, Follows p m → @Claim.valid m p c) :
    @Claim.valid (interpretation p r) p c ∧ Holds p r c := by
  cases c with
  | «example» a =>
    have done := closedValid (a := a) defs ok proof
    exact ⟨done,done⟩
  | obligation g =>
    have done := questionValid (g := g) defs ok proof
    exact ⟨stronger done,fun ρ fit => done ρ (admits.mpr fit)⟩

theorem transferred (ok : check bs = some (p,t,r)) (proofs : Generated.AllGoals p t) :
    Exact p r t := by
  obtain ⟨input,made,audit,checked,laws⟩ := inspected ok
  have defs := (WindowsMeaning.inspected input).2.1
  have all : ∀ a ∈ Carriers.rows t, @Claim.valid (interpretation p r) p a ∧ Holds p r a := by
    intro a mem
    apply atClaim defs (checked a mem)
    rcases List.mem_append.mp mem with visible | internal
    · exact fun m law => proofs m law a visible
    obtain ⟨g,hit,rfl⟩ := List.mem_map.mp internal
    exact fun m law => Laws.valid (m := m) law (laws g hit)
  letI : Meaning := interpretation p r
  refine ⟨Discharged.restore made ?_ ?_,fun a mem =>
    ⟨Carriers.supplies (List.all_eq_true.mp audit a mem),(all a mem).2⟩⟩
  · exact fun a mem => (all a (List.mem_append_left _ mem)).1
  exact fun g mem => (all (.obligation g)
    (List.mem_append_right _ (List.mem_map.mpr ⟨g,mem,rfl⟩))).1

#print axioms inspected
#print axioms carrierCheck
#print axioms atClaim
#print axioms transferred
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Bounded
