import HostMixedShutdownPassageBalancePoll

/-! Seed the accepted count at zero. The uncapped fused
    read may issue the first socket without an intervening
    scheduler step. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Mutex.Accept.Continuous
variable {p : Schema.Program} {level minimum slice : Nat} {worker caller : Raw.Budget}
    {o : Heap.Oracle} {v : Mutex.Start} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs}

namespace Passage.Frontier
open Mutex.Accept
open Listener.Configured (send sent time)
open Listener.Configured.Reply
variable {f : Func} {body : Raw.Block} {l : Raw.Loop} {fd : Int}
    {cap total n added : Nat} {j u : Signal.Joint} {k : Signal.Choice}
    {w a child : Mutex.Start} {xs : List Nat} {ks : List Turn}
    {setup : EchoParent.SetupSpans} {mark : EchoParent.Spans} {hi lo : Schema.Span}

namespace ListenerSteps
variable {b : Raw.Budget} {i tag now : Nat} {sp : Shutdown.Spans}
    {s t : Mutex.Table} {yes : Bool}

local notation "system" => PoolCounter.installed p service level minimum slice worker caller o

variable {act : Mutex.Act} {q : Mutex.Start} {x : Int}

namespace Balance
open Publication (reader model idle readSetup)
variable {req : HostBox.Request emptyObs} {r : Sample emptyObs} {x₀ : Second emptyObs}
    {plan : Decision.Plan} {addr : Int} {y : Trial emptyObs} {job : Constructor.Request}
    {bs : List UInt8} {due : List Nat} {count : Nat} {flag : Bool}

local notation "path" => Path p worker slice system cap

theorem seed (bound : cap ≤ EchoCounter.ceiling)
    (src : Source p f body l worker slice)
    (layout : Capacity.Layout p f body setup) (base : Capacity.Frame p f a)
    (live : Capacity.Local p f (store a) fd cap) (fresh : Blank (store a))
    (slots : LateSlots f a) (late : 38 ≤ a.ctrl.ticks)
    (atTest : a.ctrl = OptionStep.frame body 17 a.ctrl.ticks)
    (start : Capacity.Entry p level a (headerAt a body l a.ctrl.ticks cap) cap)
    (room : cap = 0 → a.ctrl.ticks+19 ≤ Listener.allowance minimum slice a)
    (n : Nat) : path 0 a n := by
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
    | true => exact first bound src result blank kept nextTime n
    | false =>
      simp only [Bool.false_eq_true,if_false] at result
      exact launch src (openFork result read ops) (result.spare read ops blank)
        kept nextTime (fun _ => rfl) (fun _ h => recurrent bound src h n)
  have wide := src.wide
  have paid : a.ctrl.ticks + 7 ≤ Listener.allowance minimum slice a :=
    Nat.le_trans (Nat.add_le_add_left (by omega : 7 ≤ slice) _) (Nat.le_max_right _ _)
  rw [if_pos ⟨late,off⟩,if_pos paid] at step
  have nextTime : 38 ≤ v.ctrl.ticks := by
    change 38 ≤ a.ctrl.ticks + Capacity.cost cap + 3
    omega
  exact .keep (by rw [site];decide) step (first bound src here (fresh.header cap) slots.seed nextTime n)

#print axioms seed
end Balance
end ListenerSteps
end Passage.Frontier
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
