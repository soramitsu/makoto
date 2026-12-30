import HostMixedCapacityWake

/-! Rejoin the original main body at site 30. The zero branch
    writes its sentinel without consulting the scheduler. The
    positive branch copies the result of the checked intrinsic. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs grant)
open Mutex.Accept
open Listener.Positive (steps identify)
open EchoParent (SetupSpans noWake wake testZero currentOp)
open EchoReceive (numberLive bitLive numberFree bitFree putOther)
variable {p : Schema.Program} {f g : Schema.Func}
    {req service : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Plan} {addr : Int} {cap : Nat} {y : Trial emptyObs} {j : Constructor.Request}
    {minimum slice level n k : Nat} {worker b u : Raw.Budget} {o : Heap.Oracle}
    {a v w : Mutex.Start} {t : Mutex.Table} {z : SetupSpans}
    {body : Raw.Block} {s s' : Store} {c c' : Raw.Config Raw.Window}

variable {fd : Int} {xs : List Nat}

def waiter (cap : Nat) : Int := if cap = 0 then 0 else 1

def cost (cap : Nat) := if cap = 0 then 3 else 4

def assignedSlot (s : Store) (cap : Nat) :=
  let t := compared s cap
  EchoReceive.put (if cap = 0 then t else taskSlot t) 19 (number (waiter cap) .U64)

def joined (a : Mutex.Start) (body : Raw.Block) (n cap : Nat) :=
  Mutex.movedTo a (OptionStep.frame body 19 (n+cost cap)) (assignedSlot (store a) cap)

theorem assignedOK (live : Local p f s fd cap) (source : Layout p f body z) :
    let t := assignedSlot s cap
    Local p f t fd cap ∧ t.locals[19]? = some (number (waiter cap) .U64) ∧
    t.locals[18]? = some (bit (decide (cap = 0))) ∧
    t.locals[20]? = (if cap = 0 then s.locals[20]? else some (number 1 .U64)) := by
  have tested := live.compared source
  have slot : (compared s cap).locals[18]? = some (bit (decide (cap = 0))) :=
    live.toClean.atSlot (by decide) _
  have fit : Raw.Full.fits p true 64 (.Int .U64) (number (waiter cap) .U64) = true := by
    unfold waiter
    split <;> rfl
  have prior : Local p f (if cap = 0 then compared s cap else taskSlot (compared s cap)) fd cap := by
    split
    · exact tested
    exact tested.current source
  refine ⟨prior.write (by decide : 18 ≤ 19) (by decide) source.resultType fit
    (EchoReceive.numberFree ..),prior.toClean.atSlot (by decide) _,?_,?_⟩
  · unfold assignedSlot
    rw [putOther (by decide : 19 ≠ 18)]
    split
    · exact slot
    exact (putOther (by decide : 20 ≠ 18)).trans slot
  unfold assignedSlot
  rw [putOther (by decide : 19 ≠ 20)]
  split
  · exact putOther (by decide : 18 ≠ 20)
  exact tested.toClean.atSlot (by decide) _

theorem noTask (base : Frame p f a) (live : Local p f (store a) fd 0)
    (source : Layout p f body z) (paid : n+3 ≤ b.steps) :
    steps b p f (27::0::xs) (chosen a body z n 0) =
      steps b p f xs (joined a body n 0) := by
  let s := compared (store a) 0
  let t := EchoReceive.put s 19 (number 0 .U64)
  have eval : Raw.Full.compute s EchoParent.zero = .ok (number 0 .U64,s) := by cbv
  have valid : Local p f t fd 0 := (assignedOK live source).1
  have read : (noWake z)[0]? = some ⟨.Let 19 EchoParent.zero,27,z.off⟩ := rfl
  refine (bind (tail := [.block ⟨body,19⟩]) (xs := 0::xs) base valid read
    (by omega : n+2 < b.steps) (EchoParent.bindStep base.caller
      (live.compared source).toClean (by decide) eval (numberLive ..))).trans ?_
  exact pop base valid (by rfl : (noWake z)[1]? = none) ⟨body,19⟩ b (n+3)

theorem useTask (base : Frame p f a) (live : Local p f (store a) fd cap)
    (source : Layout p f body z) (bounded : cap ≠ 0) (paid : n+4 ≤ b.steps) :
    steps b p f (29::0::xs) (afterCall a body z (n+2) (compared (store a) cap)) =
      steps b p f xs (joined a body n cap) := by
  let u := taskSlot (compared (store a) cap)
  let t := EchoReceive.put u 19 (number 1 .U64)
  have valid : Local p f t fd cap := by
    have seen := (assignedOK live source).1
    simp only [assignedSlot,waiter,if_neg bounded] at seen
    exact seen
  have read : (wake z)[1]? = some ⟨.Let 19 (.Use (.Copy 20)),29,z.value⟩ := rfl
  have here : u.locals[20]? = some (number 1 .U64) :=
    (live.compared source).toClean.atSlot (by decide) _
  refine (bind (tail := [.block ⟨body,19⟩]) (xs := 0::xs) base valid read
    (by omega : n+3 < b.steps) (EchoParent.useStep base.caller
      ((live.compared source).current source).toClean (by decide) here (numberLive ..))).trans ?_
  simp only [joined,cost,assignedSlot,waiter,if_neg bounded]
  exact pop base valid (by rfl : (wake z)[2]? = none) ⟨body,19⟩ b (n+4)

theorem choice (h : Context p req r x q addr cap) (ok : checked p = true)
    (positive : 0 ≤ descriptor x addr) (filled : Filled p r x y)
    (mk : make p req.budget (node req r x q addr y) = some j)
    (paid : (position r x q y).ticks+10+cost cap ≤ b.steps) :
    let a := parentAt (node req r x q addr y) j (code r x q)
    let w := joined a (code r x q) a.ctrl.ticks cap
    (store w).locals[19]? = some (number (waiter cap) .U64) ∧
      (if cap = 0 then steps b p r.parent [25,26,27,0] a = some w
       else ∃ v u, steps b p r.parent [25,26] a = some v ∧
         identify p b v = some u ∧ Listener.Positive.Current p b v u ∧
         steps b p r.parent [29,0] u = some w) := by
  intro a w
  obtain ⟨z,source⟩ := layout h ok
  obtain ⟨base,live,free⟩ := start h source positive filled mk
  have ctrl : a.ctrl = OptionStep.frame (code r x q) 17 a.ctrl.ticks := rfl
  change a.ctrl.ticks+cost cap ≤ b.steps at paid
  refine ⟨(assignedOK live source).2.1,?_⟩
  split
  next zero =>
    subst cap
    change a.ctrl.ticks+3 ≤ b.steps at paid
    exact (test (xs := [27,0]) base live source ctrl (by omega : a.ctrl.ticks+2 ≤ b.steps)).trans
      (noTask (xs := []) base live source paid)
  next bounded =>
    rw [cost,if_neg bounded] at paid
    obtain ⟨hit,current⟩ := task base live source bounded free (by omega : a.ctrl.ticks+3 ≤ b.steps)
    exact ⟨_,_,test (xs := []) base live source ctrl (by omega),hit,current,
      useTask (xs := []) base live source bounded paid⟩

#print axioms assignedOK
#print axioms noTask
#print axioms useTask
#print axioms choice
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
