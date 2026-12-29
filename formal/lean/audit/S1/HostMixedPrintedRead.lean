import HostMixedPrinted

/-! Keep text comparison on the same run of packet generation and
    label binding. The release wrapper chooses the profile separately. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

def read (source : Option Schema.Program) (profile : Profile) (seen : Ukehi.Inventory)
    (printed : List String) : Option (Schema.Program × Packet × List Ukehi.Line) := do
  let p ← source
  let t ← generate p
  let ls ← bindLabels p t seen profile
  guard (compareText p ls printed)
  return (p,t,ls)

variable {source : Option Schema.Program} {profile : Profile}
    {seen : Ukehi.Inventory} {printed : List String} {p : Schema.Program}
    {t : Packet} {ls : List Ukehi.Line}

theorem readIff : read source profile seen printed = some (p,t,ls) ↔
    source = some p ∧ generate p = some t ∧ bindLabels p t seen profile = some ls ∧
      ls.mapM (render p) = some printed := by
  simp only [read,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    matched,Option.pure_def,Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨_,first,_,gen,_,tag,_,ok,rfl,rfl,rfl⟩
    exact ⟨first,gen,tag,ok⟩
  exact fun ⟨first,gen,tag,ok⟩ => ⟨p,first,t,gen,ls,tag,(),ok,rfl,rfl,rfl⟩

theorem noChange {other : List String}
    (ok : read source profile seen printed = some (p,t,ls)) (changed : other ≠ printed) :
    read source profile seen other = none := by
  obtain ⟨first,gen,tag,text⟩ := readIff.mp ok
  cases next : read source profile seen other with
  | none => rfl
  | some result =>
    obtain ⟨q,s,rows⟩ := result
    obtain ⟨another,made,keys,proposed⟩ := readIff.mp next
    cases Option.some.inj (first.symm.trans another)
    cases Option.some.inj (gen.symm.trans made)
    cases Option.some.inj (tag.symm.trans keys)
    exact False.elim (changed (Option.some.inj (proposed.symm.trans text)))

#print axioms readIff
#print axioms noChange
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
