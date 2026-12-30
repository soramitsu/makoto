import HostMixedAllPublished

/-! Share the identifier view across the two readers without
    interchanging their tag rules or declaration checks. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

inductive Profile where
  | one | two

def Profile.rules : Profile → Nat
  | .one => 1
  | .two => 2

def bindLabels (p : Schema.Program) (t : Packet) (seen : Ukehi.Inventory) :
    Profile → Option (List Line)
  | .one => do
    guard (Discharged.check p t seen)
    return lines p t
  | .two => do
    let rs ← Ukehi.review p t seen
    return stream p t rs

structure Aligned (p : Schema.Program) (t : Packet) (profile : Profile)
    (seen : Ukehi.Inventory) (ls : List Line) : Prop where
  generated : generate p = some t
  header : seen.package = p.package ∧ p.entry = some seen.entry ∧ seen.rules = profile.rules
  slots : seen.bodies = owners p
  unique : (seen.goals.map Ukehi.Label.id).Nodup
  labels : ls.map Prod.fst = seen.goals
  terms : ls.map Prod.snd = published t
  external : profile = .two → extra t = []

variable {p : Schema.Program} {t : Packet} {seen : Ukehi.Inventory}
    {ls : List Line} {profile : Profile}

theorem one (gen : generate p = some t) (hit : Discharged.check p t seen = true) :
    Aligned p t .one seen (lines p t) := by
  obtain ⟨_,entry,same,unique⟩ := matched hit
  refine ⟨gen,⟨?_,entry,?_⟩,?_,unique,?_,grouped gen,by intro h;contradiction⟩
  · exact (congrArg Ukehi.Inventory.package same).symm
  · exact (congrArg Ukehi.Inventory.rules same).symm
  · exact (congrArg Ukehi.Inventory.bodies same).symm
  exact congrArg Ukehi.Inventory.goals same

theorem two {rs : List Ukehi.Row} (gen : generate p = some t)
    (hit : Ukehi.review p t seen = some rs) : Aligned p t .two seen (stream p t rs) := by
  obtain ⟨ok,entry,tagged,same,unique⟩ := Ukehi.admitted.mp hit
  refine ⟨gen,⟨?_,entry,?_⟩,?_,unique,?_,?_,fun _ => noLaws ok⟩
  · exact (congrArg Ukehi.Inventory.package same).symm
  · exact (congrArg Ukehi.Inventory.rules same).symm
  · exact (congrArg Ukehi.Inventory.bodies same).symm
  · exact congrArg Ukehi.Inventory.goals same
  exact (generated gen tagged).trans (emitted ok).symm

theorem aligned (gen : generate p = some t)
    (hit : bindLabels p t seen profile = some ls) : Aligned p t profile seen ls := by
  cases profile with
  | one =>
    simp only [bindLabels,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Static.guarded,Option.pure_def,Option.some.injEq] at hit
    obtain ⟨_,checked,rfl⟩ := hit
    exact one gen checked
  | two =>
    simp only [bindLabels,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at hit
    obtain ⟨_,checked,rfl⟩ := hit
    exact two gen checked

#print axioms one
#print axioms two
#print axioms aligned
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding
