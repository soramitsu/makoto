import HostMixedCallLaws

/-! Rules v1 observations for ordinary packages. Check each
    lemma body, reject refinement types and bind each
    validity premise to the actual observed order. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192

open Ukehi

def plain (p : Schema.Program) : Bool :=
  p.types.all (fun t => !(t matches .Refine _)) &&
  p.lemmas.all (·.body.isSome) &&
  p.fns.all (fun f => f.body.isSome == f.intrinsic.isNone) &&
  (bodies p).all (fun x => (Raw.Full.Goal.goals p x.1).isSome)

def expected (p : Schema.Program) (t : Packet) (entry : Nat) : Ukehi.Inventory :=
  ⟨p.package,entry,1,owners p,(lines p t).map Prod.fst⟩

def check (p : Schema.Program) (t : Packet) (seen : Ukehi.Inventory) : Bool :=
  plain p && p.entry.any (fun i => agrees (expected p t i) seen)

def observe (bs : List UInt8) (seen : Ukehi.Inventory) : Option (Schema.Program × Packet) := do
  let p ← WindowRows.decode bs
  let t ← generate p
  guard (check p t seen)
  return (p,t)

variable {p : Schema.Program} {t : Packet} {bs : List UInt8} {seen : Ukehi.Inventory}

theorem matched (hit : check p t seen = true) :
    plain p = true ∧ p.entry = some seen.entry ∧
    expected p t seen.entry = seen ∧ (seen.goals.map Ukehi.Label.id).Nodup := by
  simp only [check,Bool.and_eq_true,Option.any_eq_true,agrees,decide_eq_true_eq] at hit
  obtain ⟨supported,i,here,same,distinct⟩ := hit
  cases same
  exact ⟨supported,here,rfl,distinct⟩

theorem atId (hit : check p t seen = true) (gen : generate p = some t)
    {n : Nat} {key : Ukehi.Label} (pos : seen.goals[n]? = some key) :
    ∃ g, (published t)[n]? = some g ∧ (lines p t)[n]? = some (key,g) := by
  have labels : (lines p t).map Prod.fst = seen.goals :=
    congrArg Ukehi.Inventory.goals (matched hit).2.2.1
  rw [← labels,List.getElem?_map] at pos
  obtain ⟨⟨_,g⟩,atLine,rfl⟩ := Option.map_eq_some_iff.mp pos
  exact ⟨g,by rw [← grouped gen,List.getElem?_map,atLine];rfl,atLine⟩

def AtEach [Meaning] (p : Schema.Program) (t : Packet) (seen : Ukehi.Inventory) : Prop :=
  ∀ (n : Nat) key, seen.goals[n]? = some key →
    ∃ g, (lines p t)[n]? = some (key,g) ∧ g.valid p

theorem equivalent [Meaning] (hit : check p t seen = true) (gen : generate p = some t) :
    Ordered p t ↔ AtEach p t seen ∧ ∀ g ∈ extra t, g.Valid p := by
  rw [divide gen]
  refine and_congr_left' ⟨?_,?_⟩
  · intro good i key atKey
    obtain ⟨g,atG,atLine⟩ := atId hit gen atKey
    exact ⟨g,atLine,good g (List.mem_iff_getElem?.mpr ⟨i,atG⟩)⟩
  intro good g mem
  rw [← grouped gen] at mem
  obtain ⟨⟨key,x⟩,inside,rfl⟩ := List.mem_map.mp mem
  obtain ⟨i,atLine⟩ := List.mem_iff_getElem?.mp inside
  have labels : (lines p t).map Prod.fst = seen.goals :=
    congrArg Ukehi.Inventory.goals (matched hit).2.2.1
  obtain ⟨_,same,valid⟩ := good i key (by rw [← labels,List.getElem?_map,atLine];rfl)
  cases Option.some.inj (atLine.symm.trans same)
  exact valid

theorem issued : observe bs seen = some (p,t) ↔
    Raw.decodeAll bs = some p ∧ generate p = some t ∧ check p t seen = true := by
  simp only [observe,WindowRows.decode,Raw.decodeAll,Raw.decodeAt,Raw.packQuickEq,
    Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨_,ok,_,gen,_,hit,rfl,rfl⟩
    exact ⟨ok,gen,hit⟩
  exact fun ⟨ok,gen,hit⟩ => ⟨p,ok,t,gen,(),hit,rfl,rfl⟩

theorem decoded (hit : observe bs seen = some (p,t)) (static : StaticPart p)
    (model : ∃ m, Raw.Full.Goal.Follows p m) (plans : Plans p)
    (decl : HostReserve.Bridge.declarations p = true)
    (rows : ∀ m, Raw.Full.Goal.Follows p m → @AtEach m p t seen)
    (laws : ∀ m, Raw.Full.Goal.Follows p m → ∀ g ∈ extra t, @Obligation.Valid m p g) :
    HostReserve.VC.Package.Certified bs p ∧ ∀ drivers, Coverage.Certified bs p drivers := by
  obtain ⟨dec,gen,matchIds⟩ := issued.mp hit
  have regular : Ready p := by
    refine ⟨static,fun i f here body => ?_⟩
    have early := (Bool.and_eq_true_iff.mp (matched matchIds).1).2
    exact List.all_eq_true.mp early (f,i)
      (List.mem_filter.mpr ⟨List.mk_mem_zipIdx_iff_getElem?.mpr here,body⟩)
  have base : Basis p := ⟨model,plans,decl,.inl regular⟩
  have valid : Valid p t := fun m eqs =>
    (equivalent matchIds gen).mpr ⟨rows m eqs,laws m eqs⟩
  exact ⟨certified dec base valid,fun drivers => (complete dec base valid drivers).2.1⟩

theorem certifiedIds {r : WindowsContracts.Route}
    (ok : Coverage.release bs r = some p) (standard : regularRoute r = true)
    (hit : observe bs seen = some (p,t)) :
    (∀ m, Raw.Full.Goal.Follows p m → @AtEach m p t seen ∧
      ∀ g ∈ extra t, @Obligation.Valid m p g) ∧
    HostReserve.VC.Package.Certified bs p ∧ ∀ drivers, Coverage.Certified bs p drivers := by
  obtain ⟨_,gen,matchIds⟩ := issued.mp hit
  have eligibleRoute : eligible r = true := by cases r <;> first | rfl | contradiction
  obtain ⟨_,made,valid⟩ := inventory ok eligibleRoute
  cases Option.some.inj (made.symm.trans gen)
  have all (m : Meaning) (eqs : Raw.Full.Goal.Follows p m) :
      @AtEach m p t seen ∧ ∀ g ∈ extra t, @Obligation.Valid m p g :=
    (equivalent matchIds gen).mp (valid m eqs)
  have base := basis ok
  obtain ⟨m,eqs⟩ := base.model
  exact ⟨all,decoded hit (regular eqs ok standard).toStaticPart base.model base.plans base.decl
    (fun k h => (all k h).1) (fun k h => (all k h).2)⟩

#print axioms certifiedIds
#print axioms matched
#print axioms atId
#print axioms equivalent
#print axioms issued
#print axioms decoded
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged
