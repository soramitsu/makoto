import HostMixedPairService

/-! Recover the exact rights frame from the two successful
    operations. No unrelated worker or socket slot survives. -/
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

namespace Prefix
variable {minimum slice extra : Nat} {base : Drivers} {pick : Profiles.Policy}

section
variable {x : Start} {req : Request} {dest : Mutex.Start}

theorem finalStage (stage : Staged q .atomic) (made : make p b q = some req)
    (typed : req.cell.kind = .atomic)
    (wrap : wrapper p b (registered p b q req 2) = some w)
    (sel : Clock.selected (Constructor.result p b (registered p b q req 2) w o) .atomic = true)
    (pass : unwrap p b (Constructor.result p b (registered p b q req 2) w o) .atomic =
      some (dest,none)) :
    Separate dest ∧ ∀ j, j ≠ 12 → j ≠ 17 → dest.aux j = none := by
  have bit := answered stage made wrap sel pass
  have same := selectedSlot stage made wrap sel
  obtain ⟨cell,_⟩ := movedRaw stage made wrap
  have ty : w.cell.kind = .atomic := by rw [cell];exact typed
  obtain ⟨sep,other,slot,_⟩ := supplied stage made wrap o
  rw [same,if_pos bit] at slot
  rw [same] at other
  obtain ⟨⟨c,path⟩,h1,h2,h3⟩ := optionFacts pass
  obtain ⟨run,apart⟩ := unwrapOk path sep slot ty (verified wrap).positive h1 h2 h3
  cases Option.some.inj (pass.symm.trans run)
  refine ⟨apart,?_⟩
  intro j mu atom
  change setSlot (setSlot _ 14 none) 17 (some (SharedCells.wrapped w.cell)) j = _
  by_cases cleared : j = 14
  · subst j
    rfl
  have old := (other j cleared).trans (stage.2 j)
  simp only [setSlot,if_neg atom,if_neg cleared,old,staging,if_neg mu]

theorem Checked.onlyCells (h : Checked p a x) :
    Separate x.parent ∧ ∀ j, j ≠ 12 → j ≠ 17 → x.parent.aux j = none := by
  have ok := h.second
  simp only [Clock.install,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Bool.and_eq_true] at ok
  obtain ⟨req,made,w,wrap,_,⟨⟨_,sel⟩,_⟩,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i result pass
  simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,_,same,rfl⟩ := ok
  exact finalStage h.secondStage made (congrArg Tasks.Cell.kind same) wrap sel pass

theorem Checked.fixed (h : Checked p a x) : x.parent.aux = Mutex.Accept.fixed := by
  funext j
  by_cases mu : j = 12
  · subst j
    exact h.held.1
  by_cases atom : j = 17
  · subst j
    exact h.held.2
  rw [h.onlyCells.2 j mu atom]
  simp [Mutex.Accept.fixed,EchoShared.install,setSlot,mu,atom,Mutex.prior]

#print axioms finalStage
#print axioms Checked.onlyCells
#print axioms Checked.fixed
end

/-! An accept retry has no first socket. The original connected
    driver handles only a grant. Prove the resulting invalid dispatch
    at the checked accept state, independently of the service clock. -/

section
variable {x : Start} {y : Mutex.Start} {xs : List Nat} {left right : Int}

theorem Checked.noAdmission (h : Checked p a x) (slot : p.fns[10]? = some f)
    (retry : Relay.Entry.Socket.decidePath p f x.parent = some (xs,y,.retry left right)) :
    Growth.admission p x.parent = none := by
  simp [Growth.admission,h.parent.1,h.ticks.2.2,slot,retry,guard]

theorem noSocket (ticks : q.ctrl.ticks = 38) (empty : q.aux 1 = none)
    (p : Schema.Program) (o : Heap.Oracle) (worker : Raw.Budget) :
    Relay.Entry.Socket.action p o worker q = .fault .invalid := by
  have fresh : spent Raw.machine root.budget q.ctrl = false := by
    unfold spent
    split <;> simp [ticks,root]
  have no : Relay.Entry.Socket.offer p o q = none := by
    cases desc : Relay.Entry.Socket.descriptor q with
    | none => simp [Relay.Entry.Socket.offer,desc]
    | some z =>
      have no : Relay.Entry.Socket.accepted q z = false := by
        simp [Relay.Entry.Socket.accepted,Mutex.Accept.atLoop,ticks]
      simp [Relay.Entry.Socket.offer,desc,no,guard]
  simp [Relay.Entry.Socket.action,empty,fresh,ticks,Mutex.Accept.dispatch,no]

theorem Checked.unserved (h : Checked p a x)
    (miss : Growth.admission p x.parent = none)
    (req : HostBox.Request emptyObs) (worker : Raw.Budget) :
    (Rounds.workerTail p req worker).dispatch x.parent = .fault .invalid := by
  have empty := h.onlyCells.2 1 (by decide) (by decide)
  have no := noSocket h.ticks.2.2 empty p req.oracle worker
  have late : Cycle.extra p req.budget x.parent = none := by
    simp [Cycle.extra,h.ticks.2.2,guard]
  have stop : (Cycle.driver p req.oracle req.budget worker).dispatch x.parent = .fault .invalid := by
    have other : Relay.Entry.Socket.action p req.oracle worker x.parent ≠ .fault .limit := by
      rw [no]
      intro bad
      cases bad
    rw [Cycle.still late,Again.same other,no]
  simp only [Rounds.workerTail,Echo.choices,h.clear.2.1,h.clear.2.2,Option.isSome_none,
    Bool.false_eq_true,ite_false,Growth.connected,miss,Rounds.service,empty,Bool.false_and,stop]

theorem Checked.unservedBy (h : Checked p a x) (miss : Growth.admission p x.parent = none)
    (req : HostBox.Request emptyObs) (worker : Raw.Budget) :
    (Clock.checkedMachine p req worker).dispatch x.parent = .fault .invalid := by
  have halt := h.unserved miss req worker
  simp [Clock.checkedMachine,machine,driver,make,wrapper,Constructor.fallback,h.clear.1,
    Clock.checkedTail,Clock.classify,Clock.publication,h.parent.1,h.clear.2.1,h.clear.2.2,
    halt,Clock.ordinary,Clock.Decision.action]

theorem Checked.invalid (h : Checked p a x)
    (miss : Growth.admission p x.parent = none) (minimum slice : Nat)
    (worker : Raw.Budget) (i : Nat) (u : Heap.Oracle) :
    (alternate p a minimum slice worker i u).dispatch x.parent = .fault .invalid := by
  let req := recap a (Clock.allowedUntil minimum slice x.parent)
  have ref : (Clock.renew p a minimum slice worker).dispatch x.parent = .fault .invalid := h.unservedBy miss req worker
  simp [alternate,machine,driver,make,wrapper,Constructor.fallback,h.clear.1,ref]

#print axioms Checked.noAdmission
#print axioms noSocket
#print axioms Checked.unserved
#print axioms Checked.unservedBy
#print axioms Checked.invalid
end

end Prefix
end Answers
end Startup.Offset
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
