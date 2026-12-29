import HostMixedRefusedPath

/-! At the first registration the rights frame is empty. At the
    second only the mutex handle is held. Recover the wrapper's input
    and destination from this invariant and the selected option slot. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC
set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option maxRecDepth 8192

namespace Startup.Offset
open HostReserve.VC.Package.Echo.Parent (root emptyObs)
open Tasks.Transport (Agrees action)
variable {p : Schema.Program} {f : Func} {bs : List UInt8} {b : Raw.Budget}
    {q u : Mutex.Start} {k n : Nat} {o : Heap.Oracle} {m d : Mutex.Machine}
    {a : HostBox.Request emptyObs} {s : Clock.Setup} {worker : Raw.Budget}

namespace Answers
variable {r : Mutex.Table} {o u : Heap.Oracle} {i tag : Nat} {w : Wrap}
    {start x z : PoolState emptyObs} {rest : Mutex.Machine}

section
variable {kind : Tasks.Kind} {req : Request} {id : Nat}
    {v dest : Mutex.Start}

def staging (j : Nat) : Tasks.Kind → Option Makoto.S1.Value
  | .mutex => none
  | .atomic => if j = 12 then some (.shared (.mutex 1)) else none

def Staged (q : Mutex.Start) (kind : Tasks.Kind) : Prop :=
  Separate q ∧ ∀ j, q.aux j = staging j kind

theorem firstStage (h : Clock.Ready bs p a s) : Staged s.initial .mutex := by
  obtain ⟨_,_,_,opening⟩ := Dispatch.handoff.mp h.start
  have empty := opening.arrived.1.blank
  exact ⟨fun i hit => by simp [empty] at hit,fun i => by simp [empty,staging]⟩

theorem movedRaw (stage : Staged q kind) (made : make p b q = some req)
    (wrap : wrapper p b (registered p b q req id) = some w) :
    w.cell = ticket req id ∧ w.src = req.atSite.dst ∧ q.aux w.src = none := by
  have src : w.src = req.atSite.dst := by
    apply Decidable.byContradiction
    intro ne
    have hit := (verified wrap).prior
    simp only [registered,setSlot,if_neg ne,stage.2] at hit
    cases kind <;> cases ty : w.cell.kind <;> simp [staging,SharedCells.raw,ty] at hit <;>
      split at hit <;> contradiction
  obtain ⟨_,_,call,_⟩ := (prepared made).source
  refine ⟨identified (prepared made) (verified wrap) src,src,?_⟩
  rw [src]
  exact Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp call.free).2

theorem supplied (stage : Staged q kind) (made : make p b q = some req)
    (wrap : wrapper p b (registered p b q req id) = some w) (o : Heap.Oracle) :
    let v := registered p b q req id
    let z := Constructor.result p b v w o
    Separate z ∧ (∀ j, j ≠ w.site.dst → z.aux j = q.aux j) ∧
      z.aux w.site.dst = some (.optional (if o v.data.next then some (SharedCells.wrapped w.cell) else none)) ∧
      z.ctrl.ticks = q.ctrl.ticks+2 := by
  obtain ⟨_,src,empty⟩ := movedRaw stage made wrap
  have facts := verified wrap
  obtain ⟨_,_,_,_,call,_⟩ := facts.call
  obtain ⟨sep,_,slot,_⟩ := Constructor.transferred facts ((prepared made).separate stage.1 id) o
  refine ⟨sep,?_,slot,call.tick.trans (congrArg Nat.succ (issueAt made id))⟩
  intro j ne
  by_cases eq : j = w.src
  · subst j
    simp only [Constructor.result,published,setSlot,if_neg ne,if_true,empty]
  have neq : j ≠ req.atSite.dst := src ▸ eq
  simp only [Constructor.result,published,registered,setSlot,if_neg ne,if_neg eq,if_neg neq]

theorem selectedSlot (stage : Staged q kind) (made : make p b q = some req)
    (wrap : wrapper p b (registered p b q req id) = some w)
    (sel : Clock.selected (Constructor.result p b (registered p b q req id) w o) kind = true) :
    w.site.dst = optionSlot kind := by
  apply Decidable.byContradiction
  intro ne
  have other := (supplied stage made wrap o).2.1 (optionSlot kind) (Ne.symm ne)
  rw [stage.2] at other
  cases kind <;> simp [optionSlot,staging] at other <;> simp [Clock.selected,other] at sel

#print axioms firstStage
#print axioms movedRaw
#print axioms supplied
#print axioms selectedSlot
end

/-! The success arm requires actual allocation. The complementary
    reply preserves every untouched right and selects the same kind.
    Its atomic cleanup therefore owns the mutex being dropped. -/

section
variable {kind : Tasks.Kind} {req : Request} {id : Nat}
    {v dest : Mutex.Start}

theorem requiresGrant (ok : unwrap p b q kind = some (dest,none)) :
    q.aux (optionSlot kind) ≠ some (.optional none) := by
  intro refused
  have read : Makoto.S1.operand q.aux (.move (optionSlot kind)) =
      some (.optional none,setSlot q.aux (optionSlot kind) none) := by
    rw [Makoto.S1.operand,readSlot,refused]
    rfl
  have skip : Switch.acceptsPattern (.bind 1 [some (optionSlot kind+2)]) (.optional none) =
      false := rfl
  simp only [unwrap,read,Option.bind_eq_bind,Option.bind_some,skip,Bool.false_eq_true,if_false]
    at ok
  cases kind <;> simp [Option.bind_eq_some_iff] at ok

theorem answered (stage : Staged q kind) (made : make p b q = some req)
    (wrap : wrapper p b (registered p b q req id) = some w)
    (sel : Clock.selected (Constructor.result p b (registered p b q req id) w o) kind = true)
    (pass : unwrap p b (Constructor.result p b (registered p b q req id) w o) kind =
      some (dest,none)) : o (registered p b q req id).data.next = true := by
  have slot := (supplied stage made wrap o).2.2.1
  rw [selectedSlot stage made wrap sel] at slot
  cases bit : o (registered p b q req id).data.next
  · simp only [bit,Bool.false_eq_true,if_false] at slot
    exact False.elim (requiresGrant pass slot)
  rfl

theorem oppositeSlot (stage : Staged q kind) (made : make p b q = some req)
    (wrap : wrapper p b (registered p b q req id) = some w)
    (sel : Clock.selected (Constructor.result p b (registered p b q req id) w o) kind = true)
    (pass : unwrap p b (Constructor.result p b (registered p b q req id) w o) kind =
      some (dest,none)) :
    let y := flipped p b o (registered p b q req id) w
    Separate y ∧ Clock.selected y kind = true ∧ y.aux (optionSlot kind) = some (.optional none) ∧
    (kind = .atomic → ∃ h : SharedCells.Handle, y.aux 12 = some (SharedCells.wrapped h) ∧
      h.kind = .mutex ∧ 0 < h.id) := by
  have bit := answered stage made wrap sel pass
  have same := selectedSlot stage made wrap sel
  obtain ⟨apart,other,slot,_⟩ := supplied stage made wrap (fun j => !o j)
  simp only [same,bit,Bool.not_true,Bool.false_eq_true,if_false] at slot other
  refine ⟨apart,?_,slot,?_⟩
  · unfold flipped
    cases kind with
    | mutex =>
      have clear := (other 14 (by decide)).trans (stage.2 _)
      simp only [optionSlot] at slot
      simp [Clock.selected,clear,slot,staging]
    | atomic =>
      simp only [optionSlot] at slot
      simp [Clock.selected,slot]
  intro eq
  subst kind
  exact ⟨⟨1,.mutex,2⟩,(other 12 (by decide)).trans (stage.2 12),rfl,by decide⟩

#print axioms requiresGrant
#print axioms answered
#print axioms oppositeSlot
end

/-! Derive the exact second input frame by interpreting the first
    successful installation. No source-slot convention is assumed. -/

section
variable {req : Request} {dest : Mutex.Start}

theorem inherited (stage : Staged q .mutex) (made : make p b q = some req)
    (typed : req.cell.kind = .mutex)
    (wrap : wrapper p b (registered p b q req 1) = some w)
    (sel : Clock.selected (Constructor.result p b (registered p b q req 1) w o) .mutex = true)
    (pass : unwrap p b (Constructor.result p b (registered p b q req 1) w o) .mutex =
      some (dest,none)) : Staged dest .atomic := by
  have bit := answered stage made wrap sel pass
  have same := selectedSlot stage made wrap sel
  obtain ⟨cell,_⟩ := movedRaw stage made wrap
  have ty : w.cell.kind = .mutex := by rw [cell]; exact typed
  obtain ⟨sep,other,slot,_⟩ := supplied stage made wrap o
  rw [same,if_pos bit] at slot
  rw [same] at other
  obtain ⟨⟨c,path⟩,h1,h2,h3⟩ := optionFacts pass
  obtain ⟨run,apart⟩ := unwrapOk path sep slot ty (verified wrap).positive h1 h2 h3
  cases Option.some.inj (pass.symm.trans run)
  refine ⟨apart,?_⟩
  intro j
  change setSlot (setSlot _ 9 none) 12 (some (SharedCells.wrapped w.cell)) j = _
  by_cases atMutex : j = 12
  · subst j
    simp [setSlot,cell,SharedCells.wrapped,SharedCells.raw,ticket,typed,staging]
  by_cases cleared : j = 9
  · subst j
    rfl
  have old := (other j cleared).trans (stage.2 j)
  simp only [setSlot,if_neg atMutex,if_neg cleared,old,staging]

theorem secondStage (h : Clock.Ready bs p a s) : Staged s.middle .atomic := by
  have ok := h.first
  simp only [Clock.install,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Bool.and_eq_true] at ok
  obtain ⟨req,made,w,wrap,_,⟨⟨_,sel⟩,_⟩,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i result pass
  simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,_,same,rfl⟩ := ok
  exact inherited (firstStage h) made (congrArg Tasks.Cell.kind same) wrap sel pass

#print axioms inherited
#print axioms secondStage
end

end Answers
end Startup.Offset
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
