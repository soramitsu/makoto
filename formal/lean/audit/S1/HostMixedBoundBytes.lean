import HostMixedById

/-! Read the same bytes and metadata as the individual probes.
    Select the rules version from the release verifier. A version
    supplied by an observation cannot select a different checker. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

def observe (bs : List UInt8) (profile : Profile) (seen : Ukehi.Inventory) :
    Option (Schema.Program × Packet × List Line) := do
  let p ← WindowRows.decode bs
  let t ← generate p
  let ls ← bindLabels p t seen profile
  return (p,t,ls)

def choose (r : WindowsContracts.Route) : Profile :=
  if regularRoute r then .one else .two

def verify (bs : List UInt8) (r : WindowsContracts.Route) (seen : Ukehi.Inventory) :
    Option (Schema.Program × Packet × List Line) := do
  let (p,t) ← Discharged.read bs r
  let ls ← bindLabels p t seen (choose r)
  return (p,t,ls)

variable {p : Schema.Program} {t : Packet} {seen : Ukehi.Inventory}
    {ls : List Line} {profile : Profile} {bs : List UInt8} {r : WindowsContracts.Route}

theorem observed : observe bs profile seen = some (p,t,ls) ↔
    Raw.decodeAll bs = some p ∧ generate p = some t ∧ bindLabels p t seen profile = some ls := by
  simp only [observe,WindowRows.decode,Raw.decodeAll,Raw.decodeAt,Raw.packQuickEq,
    Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨_,dec,_,gen,_,bound,rfl,rfl,rfl⟩
    exact ⟨dec,gen,bound⟩
  exact fun ⟨dec,gen,bound⟩ => ⟨p,dec,t,gen,ls,bound,rfl,rfl,rfl⟩

theorem first : observe bs .one seen = some (p,t,ls) ↔
    Discharged.observe bs seen = some (p,t) ∧ lines p t = ls := by
  rw [observed,Discharged.issued]
  simp only [bindLabels,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq]
  constructor
  · rintro ⟨dec,gen,_,check,same⟩
    exact ⟨⟨dec,gen,check⟩,same⟩
  exact fun ⟨⟨dec,gen,check⟩,same⟩ => ⟨dec,gen,(),check,same⟩

theorem second : observe bs .two seen = some (p,t,ls) ↔
    ∃ rs, Ukehi.observe bs seen = some (p,t,rs) ∧ stream p t rs = ls := by
  rw [observed]
  simp only [bindLabels,Ukehi.observe,Ukehi.compare,WindowRows.decode,Raw.decodeAll,
    Raw.decodeAt,Raw.packQuickEq,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨dec,gen,rs,hit,same⟩
    exact ⟨rs,⟨p,dec,(t,rs),⟨t,gen,rs,hit,rfl⟩,rfl,rfl⟩,same⟩
  rintro ⟨rs,⟨_,dec,_,⟨_,gen,_,hit,rfl⟩,rfl,rfl,rfl⟩,same⟩
  exact ⟨dec,gen,_,hit,same⟩

theorem accepted : verify bs r seen = some (p,t,ls) ↔
    eligible r = true ∧ Coverage.release bs r = some p ∧
      observe bs (choose r) seen = some (p,t,ls) := by
  rw [observed]
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.exists,Prod.mk.injEq]
  constructor
  · rintro ⟨_,_,checked,_,hit,rfl,rfl,rfl⟩
    obtain ⟨admitRoute,read,gen⟩ := Discharged.bytes.mp checked
    exact ⟨admitRoute,read,(WindowsContracts.decoded (Coverage.accepted read).1).1,gen,hit⟩
  rintro ⟨supported,read,_,gen,hit⟩
  exact ⟨p,t,Discharged.bytes.mpr ⟨supported,read,gen⟩,ls,hit,rfl,rfl,rfl⟩

#print axioms observed
#print axioms first
#print axioms second
#print axioms accepted
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding
