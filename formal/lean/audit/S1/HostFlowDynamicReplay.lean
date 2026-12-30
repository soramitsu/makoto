import HostFlowDynamicMixed
import ValidatorBridgeReplayFull

/-! For the host route, the complete initialization report picks the
    allocation rows. Its residual frames are exactly the mixed rows
    needed at every cursor. Neither permissive candidates nor a
    separately supplied successful selection are required. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Replayed
open Schema Raw Full Raw.Full.Goal
open HostReserve.VC.Package (slot)
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage (Drivers)
open Coverage.Transcript (Row)
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open Ukehi
open ValidatorBridge.Flow.Joins Replay.Automatic
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

variable {p q : Schema.Program} {n i next : Nat} {bs observer base : List UInt8}
    {d : Document} {t : Packet} {ls : List Ukehi.Line} {drivers : Drivers}
    {profile : String} {rows : List (List UInt8)} {ids : List Nat}
    {extra : Extra} {claim : Array UInt8} {xs : List Replay.Frame}

theorem closed (ok : check extra bs n claim = some (p,xs))
    (host : choose p n = .host ids) : selection p ids = true := by
  have replay := (Replay.Automatic.restored ok).2.2.2.2
  have pass := (Replay.restored replay).1
  simp only [Interprocedural.verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Bool.and_eq_true,Option.pure_def,Option.some.injEq] at pass
  obtain ⟨_,_,_,⟨test,_⟩,rfl⟩ := pass
  rw [host] at test
  exact Interprocedural.selected test

theorem candidatesInclude (host : choose p n = .host ids) : ids ⊆ candidates p := by
  have bodySet : ids ⊆ slotsOf p := by
    intro i mem
    have sub := listed p n
    rw [Replay.Automatic.kept,host] at sub
    obtain ⟨_,_,idx,body⟩ := Interprocedural.bodySlot.mp (sub.subset mem)
    exact bodyIndex idx body
  intro i mem
  have test := ready (i := i) p n
  rw [Replay.Automatic.kept,host] at test
  obtain ⟨x,exam⟩ := Option.isSome_iff_exists.mp (test mem)
  obtain ⟨_,f,_,idx,_,accept,_⟩ := Replay.passed (Replay.Widen.frame bodySet exam)
  exact List.mem_filter.mpr ⟨bodySet mem,(Option.any_eq_true ..).mpr
    ⟨f,idx,Interprocedural.hostChecked accept⟩⟩

theorem residual (ok : check extra bs n claim = some (p,xs))
    (host : choose p n = .host ids) :
    i ∈ remaining p ids ↔ ∃ x ∈ xs, x.slot = i ∧ Residual extra bs p n x := by
  obtain ⟨_,_,slots,_,_,_,items⟩ := Replay.Automatic.source ok
  have same : Replay.Automatic.kept p n = ids := by rw [Replay.Automatic.kept,host]; rfl
  rw [pending]
  constructor
  · rintro ⟨body,away⟩
    have seen := Interprocedural.bodySlot.mpr body
    rw [← slots] at seen
    obtain ⟨x,mem,rfl⟩ := List.mem_map.mp seen
    rcases items x mem with pass|rest
    · exact False.elim (away (same ▸ pass.1))
    exact ⟨x,mem,rfl,rest.2⟩
  rintro ⟨x,mem,rfl,rest⟩
  refine ⟨Interprocedural.bodySlot.mp (slots ▸ List.mem_map_of_mem mem),?_⟩
  intro here
  rw [← same] at here
  obtain ⟨s,c,ys,yes,run⟩ := (Replay.Automatic.available (Replay.Automatic.restored ok).1).mp here
  exact rest.1 _ _ _ _ _ run yes

def Work [Meaning] (extra : Extra) (bs : List UInt8) (p : Schema.Program) (n : Nat)
    (xs : List Replay.Frame) (next : Nat) (drivers : Drivers) : Prop :=
  (∀ i ∈ Replay.Automatic.kept p n, slot HostReserve.VC.Bound.verified p next i) ∧
  ∀ cursor x, x ∈ xs → Residual extra bs p n x → Row p cursor drivers x.slot

theorem duties [Meaning] (ok : check extra bs n claim = some (p,xs))
    (host : choose p n = .host ids) (decl : HostReserve.Bridge.declarations p = true) :
    Work extra bs p n xs next drivers ↔
      Uniform ids p ∧ ∀ cursor, Coverage.AllGoals p cursor drivers := by
  rw [← dutiesIff (closed ok host) decl,Work,Duties,Replay.Automatic.kept,host,Interprocedural.entries]
  refine and_congr Iff.rfl ⟨?_,?_⟩
  · intro left cursor i mem
    obtain ⟨x,known,rfl,rest⟩ := (residual ok host).mp mem
    exact left cursor x known rest
  intro right cursor x mem rest
  exact right cursor x.slot ((residual ok host).mpr ⟨x,mem,rfl,rest⟩)

theorem fromAnswers (ok : check extra bs n claim = some (p,xs))
    (host : choose p n = .host ids) (decl : HostReserve.Bridge.declarations p = true)
    (model : Laws.modeled p id = true)
    (seen : Receipts.ServiceAnswers.inspect bs observer = some (d,q,t,ls))
    (answers : ∀ m, Raw.Full.Goal.Follows q m → @Binding.Answers m q d.inventory ls)
    (tested : ∀ m, Raw.Full.Goal.Follows p m → @Work m extra bs p n xs next drivers) :
    p = q ∧ Coverage.Transcript.Obligations p drivers ∧ Coverage.Transcript.Certified bs p drivers := by
  have dec := (Receipts.Table.readBack (Receipts.ServiceAnswers.inspected.mp seen).1).1
  have same := (Replay.Automatic.source ok).1 q |>.mp ((uniqueAt dec q).mpr rfl)
  subst q
  have all : Coverage.Transcript.Obligations p drivers := by
    refine ⟨Laws.existsMeaning model,?_⟩
    intro m eqs
    letI : Meaning := m
    exact ⟨(Receipts.ServiceAnswers.generated seen (answers m eqs)).1,
      ((duties ok host decl).mp (tested m eqs)).2⟩
  exact ⟨rfl,all,Coverage.Transcript.correct dec all⟩

theorem fromReceipts (ok : check extra bs n claim = some (p,xs))
    (host : choose p n = .host ids) (decl : HostReserve.Bridge.declarations p = true)
    (model : Laws.modeled p id = true)
    (verified : Receipts.Table.verify bs observer profile base rows = some (d,q,t,ls))
    (two : Receipts.version d = .two)
    (tested : ∀ m, Raw.Full.Goal.Follows p m → @Work m extra bs p n xs next drivers) :
    p = q ∧ Coverage.Transcript.Obligations p drivers ∧ Coverage.Transcript.Certified bs p drivers := by
  have h := Receipts.Table.checked verified
  apply fromAnswers ok host decl model (Receipts.ServiceAnswers.inspected.mpr ⟨h.audited,two⟩) _ tested
  intro m eqs
  letI : Meaning := m
  exact (h.printed.bound.service two).mp (h.valid m eqs)

#print axioms closed
#print axioms candidatesInclude
#print axioms residual
#print axioms duties
#print axioms fromAnswers
#print axioms fromReceipts
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Replayed
