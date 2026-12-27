import EchoPoolFinish

/-! The final worker is selected before the parent's detach. This is
    a permitted order even if the worker is already done at detach.
    Resume the parent, perform its listener close and poll the same
    atomic that the worker incremented. -/
namespace Makoto.S1.HostLive.StaticFlow.Worker.Joint
open Schema Raw Full Goal Tasks Tasks.Rights
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {ctx : Context} {a : Tail} {r u : Pool} {fd parent old cap : Int}
    {i : TaskId} {up : Store} {x y : Nat}

theorem stop (ctx : Context) (a : Tail)
    (recognize : EchoCounter.recognize (a.atomic .poll) = some .poll)
    (decision : EchoCounter.decision a.parent a.poll cap = .ok true)
    (live : r.tasks.read mainId = some (.live 10 ⟨ctx.cells.parent fd parent,.parent⟩))
    (count : r.cells.read ctx.cells.counterId =
      some ⟨.atomic,ctx.cells.counterTag,EchoCounter.word cap⟩) :
    Reachable (service ctx a) (.running r) (.exit (number 0 .U8)) := by
  let q := ctx.cells.parent fd parent
  let m := service ctx a
  let done := replied q 44 a.listenerStatus
  let w : Node := ⟨done,.parent⟩
  let one := r.resume mainId 10 w
  have close : Step m (.running r) (.running one) := by
    refine .schedule live ?_
    change Fire m r mainId 10 (.host (· = number a.listenerStatus .I64) (fun _ => w)) _
    exact .host rfl
  have oneLive : one.tasks.read mainId = some (.live 10 w) := by
    simp [one,Tasks.Pool.resume,Table.put]
  let two := EchoCounter.after one mainId 10 ctx.cells.counterId ctx.cells.counterTag
    .poll (save done .parent) cap
  let tested : Node := ⟨set done 46 (.num .u64 cap),.parent⟩
  have poll : Step m (.running one) (.running two) := by
    refine .schedule oneLive ?_
    change Fire m one mainId 10 (atomic ctx a w .poll) _
    rw [issued ctx a w .poll recognize]
    exact (EchoCounter.transition (m := m) (r := one) rfl count).mpr rfl
  have twoLive : two.tasks.read mainId = some (.live 10 tested) := EchoCounter.continued
  have ret : m.dispatch tested = .ret (number 0 .U8) := by
    change (match EchoCounter.decision a.parent a.poll cap with
      | .ok true => _
      | _ => _) = _
    rw [decision]
  refine .step (.step (.step .refl close) poll) (.schedule twoLive ?_)
  rw [ret]
  exact .exit rfl

private theorem chain {m : Driver} {s t z : Tasks.State Node EchoLock.V S1.Fault}
    (left : Reachable m s t) (right : Reachable m t z) : Reachable m s z := by
  induction right with
  | refl => exact left
  | step _ step ih => exact .step ih step

structure Terminal (ctx : Context) (a : Tail) (r : Pool) (fd parent old : Int) (x y : Nat) : Prop where
  prefixRun : ∃ u, Result {ctx with rest := blocked} r fd parent x y u ∧
    Reachable (service ctx a) (.running r) (.running u)
  released : ∃ u,
    Reachable (service ctx a) (.running r) (.running u) ∧
    Good owns u ∧
    u.tasks.read mainId = some (.live 10 ⟨ctx.cells.parent fd parent,.parent⟩) ∧
    u.tasks.read r.tasks.next = some (.done 14 Full.unit) ∧
    (∀ k ticket, Holds owns u k ticket → ticket.key ≠ .worker r.tasks.next) ∧
    u.cells.read ctx.cells.mutexId = some ⟨.mutex,2,total x y ctx.events⟩ ∧
    u.cells.read ctx.cells.counterId =
      some ⟨.atomic,ctx.cells.counterTag,EchoCounter.word (plus old)⟩ ∧
    Reachable (service ctx a) (.running u) (.exit (number 0 .U8))
  detach : EchoDetach.run ctx.program (back ctx.cells fd parent r.tasks.next).snapshot =
    some (some r.tasks.next,ctx.cells.parent fd parent)
  cleanup : EchoTransfer.endSlots (ctx.cells.parent fd parent).slots =
    some (setSlot (setSlot (ctx.cells.parent fd parent).slots 17 none) 12 none)
  exits : Reachable (service ctx a) (.running r) (.exit (number 0 .U8))

theorem terminal (h : Result {ctx with rest := blocked} r fd parent x y u)
    (fork : EchoParent.Fork ctx.program ctx.cells fd parent up)
    (ok : EchoDetach.check ctx.program = true)
    (recognized : ∀ t, EchoCounter.recognize (a.atomic t) = some t)
    (found : r.cells.read ctx.cells.counterId =
      some ⟨.atomic,ctx.cells.counterTag,EchoCounter.word old⟩)
    (decision : EchoCounter.decision a.parent a.poll (plus old) = .ok true) :
    Terminal ctx a r fd parent old x y := by
  have ne : r.tasks.next ≠ mainId := by
    intro eq
    have child := h.worker
    rw [eq,h.main] at child
    cases child
  have counts := (h.cells _ ctx.cells.legal.2.2.symm).trans found
  have begin := transfer (ctx := ctx) a h.reached
  obtain ⟨v,moved,stable,done,increment,preserved,rest⟩ :=
    returned (ctx := ctx) a (recognized .service) h.good ne h.worker counts
  have still := (preserved mainId ne.symm).trans h.main
  obtain ⟨dispatch,step,valid,unused,live,worker⟩ := detach (ctx := ctx) a fork ok stable still
  have endRun := stop ctx a (recognized .poll) decision live increment
  have trace := (chain begin moved).step step
  exact ⟨⟨u,h,begin⟩,⟨_,trace,valid,live,worker.trans done,unused,
    (rest _ ctx.cells.legal.2.2).trans h.stats,increment,endRun⟩,dispatch,
    EchoTransfer.cleanup fork.ready,chain trace endRun⟩

#print axioms stop
#print axioms terminal
end Makoto.S1.HostLive.StaticFlow.Worker.Joint
