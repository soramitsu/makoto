import HostMixedShutdownPassageFrontierPoll

/-! At site 25 zero capacity fuses the setup and the first read.
    The budget covers the full socket branch even on an uncapped
    listener. A positive capacity takes the separate setup turn. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Listener.Configured (time)
open Mutex.Accept.Continuous
variable {p : Schema.Program} {level minimum slice : Nat} {worker caller : Raw.Budget}
    {o : Heap.Oracle} {v : Mutex.Start} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs}

namespace Passage.Frontier
open Mutex.Accept
open Listener.Configured (send sent time)
open Listener.Configured.Reply
open Interrupt.Restart (First Front Reached)
variable {f : Func} {body : Raw.Block} {l : Raw.Loop} {fd : Int}
    {cap total n added : Nat} {j u : Signal.Joint} {k : Signal.Choice}
    {w a child : Mutex.Start} {xs : List Nat} {ks : List Turn}
    {setup : EchoParent.SetupSpans} {mark : EchoParent.Spans} {hi lo : Schema.Span}

local notation "system" => PoolCounter.installed p service level minimum slice worker caller o


theorem unfoldRead {b : Raw.Budget} (here : InLoop p f body l fd cap v)
    (fresh : Blank (store v)) (slots : LateSlots f v)
    (loop : Raw.Retry.listener body = some l) (src : Script p f l mark)
    (ops : Tail f l hi lo) (paid : v.ctrl.ticks+socketCost cap ≤ b.steps) :
    ∃ flag w, Listener.Configured.receive p b v = some (flag,w,answer v fd) ∧
      (Listener.Configured.discover p b f 41 v).isSome = true ∧
      Blank (store w) ∧ LateSlots f w ∧
      if flag then InLoop p f body l fd cap w else Arrived p f body l fd cap w (answer v fd) := by
  obtain ⟨_,_,_,hit,_,free,_⟩ := here.preserved fresh loop src ops paid
  obtain ⟨_,_,_,again,_,kept,_⟩ := LateSlots.advance here slots loop src ops paid
  cases Option.some.inj (again.symm.trans hit)
  by_cases failed : answer v fd < 0
  · have cost : errorCost cap ≤ socketCost cap := by
      unfold errorCost socketCost
      split <;> decide
    obtain ⟨w,read,path,_,next⟩ :=
      here.negative loop src failed (Nat.le_trans (Nat.add_le_add_left cost _) paid)
    cases Option.some.inj (hit.symm.trans read)
    exact ⟨_,_,read,Option.isSome_iff_exists.mpr ⟨_,path⟩,free,kept,next⟩
  obtain ⟨w,read,path,_,done⟩ := here.positive loop src ops (Int.not_lt.mp failed) paid
  cases Option.some.inj (hit.symm.trans read)
  exact ⟨_,_,read,Option.isSome_iff_exists.mpr ⟨_,path⟩,free,kept,done⟩

theorem seed (src : Source p f body l worker slice)
    (layout : Capacity.Layout p f body setup) (base : Capacity.Frame p f a)
    (live : Capacity.Local p f (store a) fd cap) (fresh : Blank (store a))
    (slots : LateSlots f a) (late : 38 ≤ a.ctrl.ticks)
    (atTest : a.ctrl = OptionStep.frame body 17 a.ctrl.ticks)
    (start : Capacity.Entry p level a (headerAt a body l a.ctrl.ticks cap) cap)
    (room : cap = 0 → a.ctrl.ticks+19 ≤ Listener.allowance minimum slice a)
    (n : Nat) : Prefix p system a n := by
  let v := headerAt a body l a.ctrl.ticks cap
  have here : InLoop p f body l fd cap v := ⟨a,_,_,true,base,Empty.initial live layout,rfl⟩
  have site : Again.atPC a = 25 := by
    obtain ⟨_,h⟩ := layout.test
    rw [Again.atPC,atTest]
    simp [OptionStep.frame,Raw.Full.place,Raw.machine,Raw.advance,h]
  have step := start.dispatch (minimum := minimum) (slice := slice) (worker := worker)
    (b := caller) (o := o) (m := OptionStep.returning p level minimum slice worker
      (Clock.renew p service minimum slice worker))
  by_cases off : cap = 0
  · subst cap
    obtain ⟨mark,read⟩ := src.read
    obtain ⟨hi,lo,ops⟩ := src.operations
    let b := time level minimum slice a
    have paid : v.ctrl.ticks+socketCost 0 ≤ b.steps := room rfl
    obtain ⟨flag,w,hit,short,blank,kept,result⟩ :=
      unfoldRead here (fresh.header 0) slots.seed src.loop read ops paid
    have forward := prefixAt base live layout atTest src.loop
      (by exact Nat.le_trans (Nat.le_add_right _ 13) (room rfl) : a.ctrl.ticks+6 ≤ b.steps)
    have receive := forward.forward layout.fn (atDecision base live layout atTest).reader
      (Nat.le_add_right _ 6) rfl (by decide : sites.length+41 ≤ 48) short hit
    rw [if_neg (by simp),reading,if_neg (Nat.not_lt.mpr late), receive] at step
    refine .keep (by rw [site];decide) step ?_
    have nextTime : 38 ≤ w.ctrl.ticks :=
      Nat.le_trans late (Nat.le_of_lt (Listener.Configured.received receive).time.1)
    cases flag with
    | true => exact first src result blank kept nextTime n
    | false =>
      simp only [Bool.false_eq_true,if_false] at result
      exact launch src (openFork result read ops) (result.spare read ops blank)
        kept nextTime (fun _ h => recurrent src h n)
  have wide := src.wide
  have paid : a.ctrl.ticks + 7 ≤ Listener.allowance minimum slice a :=
    Nat.le_trans (Nat.add_le_add_left (by omega : 7 ≤ slice) _) (Nat.le_max_right _ _)
  rw [if_pos ⟨late,off⟩,if_pos paid] at step
  have nextTime : 38 ≤ v.ctrl.ticks := by
    change 38 ≤ a.ctrl.ticks + Capacity.cost cap + 3
    omega
  exact .keep (by rw [site];decide) step (first src here (fresh.header cap) slots.seed nextTime n)

#print axioms unfoldRead
#print axioms seed
end Passage.Frontier
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
