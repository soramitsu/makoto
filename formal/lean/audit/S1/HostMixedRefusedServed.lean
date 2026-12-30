import HostMixedRefusedFrame

/-! A successful three-turn installation has a complementary
    publication that exits with U8 value two. The real checked
    dispatch consumes the switch, possible drop and return. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC
set_option autoImplicit false
set_option maxHeartbeats 5300000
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
    {dest : Mutex.Start} {minimum slice : Nat}

theorem returned (atParent : q.ctrl.live.fid = 10) (unseen : current q = none)
    (ready : Clock.selected q kind = true) (atSlot : q.ctrl.ticks < a.budget.steps)
    (ok : unwrap p a.budget q kind = some (dest,some (number 2 .U8)))
    (fits : dest.ctrl.ticks ≤ a.budget.steps) (worker : Raw.Budget) :
    (Clock.checkedMachine p a worker).dispatch q = .ret (number 2 .U8) := by
  have room : spent Raw.machine a.budget q.ctrl = false := by
    unfold spent
    split <;> simp [atSlot]
  have go : (Clock.option p a.budget q kind).action = .ret (number 2 .U8) := by
    simp [Clock.option,ok,Clock.bound,room,Nat.not_lt_of_le fits,Clock.finish,Clock.Decision.action]
  simp only [Clock.checkedMachine,machine,driver,make,unseen,Option.bind_eq_bind,Option.bind_none,
    Constructor.fallback,wrapper,Clock.checkedTail,Clock.classify,atParent,bne_self_eq_false,
    Bool.false_eq_true,ite_false,Clock.publication,room,Bool.false_and]
  cases kind with
  | atomic =>
    change (q.aux 14).isSome = true at ready
    rw [if_pos ready]
    exact go
  | mutex =>
    simp only [Clock.selected,Bool.and_eq_true,Option.isNone_iff_eq_none] at ready
    simp only [ready.1,Option.isSome_none,Bool.false_eq_true,ite_false,if_pos ready.2]
    exact go

theorem deniedReply (stage : Staged q kind) (made : make p b q = some req)
    (wrap : wrapper p b (registered p b q req id) = some w)
    (sel : Clock.selected (Constructor.result p b (registered p b q req id) w o) kind = true)
    (pass : unwrap p b (Constructor.result p b (registered p b q req id) w o) kind =
      some (dest,none))
    (here : (Constructor.result p b (registered p b q req id) w o).ctrl.live.fid = 10)
    (unseen : current (Constructor.result p b (registered p b q req id) w o) = none)
    (room : q.ctrl.ticks + 5 ≤ a.budget.steps) (le : b.steps ≤ a.budget.steps)
    (dep : b.depth = a.budget.depth) (worker : Raw.Budget) :
    (Clock.checkedMachine p a worker).dispatch (flipped p b o (registered p b q req id) w) =
      .ret (number 2 .U8) := by
  let z := Constructor.result p b (registered p b q req id) w o
  let y := flipped p b o (registered p b q req id) w
  obtain ⟨sep,selected,slot,held⟩ := oppositeSlot stage made wrap sel pass
  have cost : z.ctrl.ticks = q.ctrl.ticks + 2 := (supplied stage made wrap o).2.2.2
  have full : z.ctrl.ticks + 3 ≤ a.budget.steps := by rw [cost];exact room
  obtain ⟨c,path,paid⟩ := flipPath pass le dep full y.aux
  have refusal : unwrapPath p a.budget y kind false = some c := path
  have denied := (unwrapDenied refusal sep slot held).1
  have ample : z.ctrl.ticks < a.budget.steps := by omega
  exact returned (q := y) (a := a) here unseen selected ample denied paid worker

#print axioms returned
#print axioms deniedReply
end

/-! A checked installation yields all three service dispatches and
    the outcome for the opposite publication at any adequate budget. -/

section
variable {kind : Tasks.Kind} {req : Request} {id : Nat}
    {dest : Mutex.Start} {minimum slice : Nat} {c : Tasks.Cell Raw.Full.Value}

theorem completeAt (wrap : wrapper p b q = some w)
    (unseen : current (Constructor.result p b q w o) = none)
    (reply : m.dispatch (flipped p b o q w) = .ret (number 2 .U8)) :
    bound p b.depth o m q = none := by
  obtain ⟨_,_,_,_,call,_⟩ := (verified wrap).call
  obtain ⟨same,after⟩ := Clock.sameWrapper (budget := earliest b.depth q) call.room
    (Nat.lt_succ_self _) rfl p w (fun j => !o j)
  have empty : current (flipped p b o q w) = none := unseen
  have paired : flipped p (earliest b.depth q) o q w = flipped p b o q w := after
  simp only [bound,readyAt,same,wrap,finished,paired,reply,empty,Option.isNone_none,
    Bool.and_self,ite_true]

theorem served (ok : Clock.install p (recap a 38) q r.cells.next kind = some (c,dest))
    (stage : Staged q kind) (room : 38 ≤ minimum)
    (early : q.ctrl.ticks + 5 ≤ minimum) (slice : Nat) (worker : Raw.Budget) :
    let m := Clock.renew p a minimum slice worker
    let b := (recap a 38).budget
    ∃ req w, let v := registered p b q req r.cells.next
             let z := Constructor.result p b v w a.oracle
             make p b q = some req ∧ wrapper p b v = some w ∧ req.cell = c ∧
             m.dispatch q = .newCell req.cell (registered p b q req) ∧
             m.dispatch v = .next z ∧ current z = none ∧ m.dispatch z = .next dest ∧
             m.dispatch (flipped p b a.oracle v w) = .ret (number 2 .U8) := by
  simp only [Clock.install,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Bool.and_eq_true,Option.isNone_iff_eq_none,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨req,made,w,wrap,_,⟨⟨⟨noneAt,here⟩,ready⟩,space⟩,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i result pass
  simp only [Option.bind_eq_some_iff,Calls.guarded,Option.pure_def,Option.some.injEq,
    Prod.mk.injEq] at ok
  obtain ⟨_,fits,rfl,rfl⟩ := ok
  let m := Clock.renew p a minimum slice worker
  let b := (recap a 38).budget
  let v := registered p b q req r.cells.next
  let z := Constructor.result p b v w a.oracle
  have same : machine p b a.oracle m = m := Clock.renewAt room p a slice worker
  have create : m.dispatch q = .newCell req.cell (registered p b q req) := by
    rw [← same]
    simp only [machine,driver,b,made]
  have deliver : m.dispatch v = .next z := by
    rw [← same]
    exact again wrap _ _
  let supplied := recap a (Clock.allowedUntil minimum slice z)
  have covered : b.steps ≤ supplied.budget.steps :=
    Nat.le_trans room (Clock.included z minimum slice).1
  have paid : result.ctrl.ticks ≤ supplied.budget.steps := Nat.le_trans fits covered
  have consume : m.dispatch z = .next result := Clock.optionStep (a := supplied) here noneAt ready
    (Nat.lt_of_lt_of_le space covered) (Clock.paidOption pass rfl paid) paid worker
  let y := flipped p b a.oracle v w
  let budget := recap a (Clock.allowedUntil minimum slice y)
  have enough : minimum ≤ budget.budget.steps := (Clock.included y minimum slice).1
  have answer : m.dispatch y = .ret (number 2 .U8) :=
    deniedReply (a := budget) stage made wrap ready pass here noneAt
      (Nat.le_trans early enough) (Nat.le_trans room enough) rfl worker
  exact ⟨req,w,made,wrap,rfl,create,deliver,noneAt,consume,answer⟩

#print axioms completeAt
#print axioms served
end

end Answers
end Startup.Offset
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
