import HostTaskRoundLockGuard

/-! A single scheduler selection preserves the mutex. A change
    records the exact captured fields and a paid callback on the
    payload present at the time of selection. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open Tasks.Selection (fork readCell readCell_iff)
open Cycle (Stamp)
variable {m : Mutex.Machine} {r t u : Mutex.Table} {yes charge : Bool}
    {q w : Mutex.Start} {s : Stamp} {misses : Nat}

open EchoLock (stats statsValue)
open EchoLock.Record (Word word recValue top)
open Mutex.Accept
variable {a : HostBox.Request emptyObs} {o : Heap.Oracle} {act : Mutex.Act}
    {worker : Raw.Budget} {id tag : Nat} {rx tx x y : Int} {d : Continuous.Lock}
    {call : Tasks.Lock Mutex.Start Raw.Full.Value Raw.Full.Fault}

inductive Change (p : Schema.Program) (worker : Raw.Budget) (q : Mutex.Start) (rx tx : Int) :
    Mutex.Act → Int → Int → Prop where
  | keep {act : Mutex.Act} (apart : ∀ tag call, act ≠ .withLock 1 tag call) :
      Change p worker q rx tx act rx tx
  | write {n ticks : Nat} {d : Continuous.Lock} {x y : Int}
      (read : Continuous.inspect p worker n q = some d)
      (id : d.request.id = 1)
      (got : d.request.got = EchoLock.Record.word x)
      (put : d.request.put = EchoLock.Record.word y)
      (hx : Word x) (hy : Word y)
      (paid : Continuous.Update p worker d (stats rx tx) (recValue rx tx x y) ticks) :
      Change p worker q rx tx (.withLock 1 2 (Continuous.call p worker d))
        (received rx x) (sent rx tx x y)

theorem statsFire (origin : Origin p worker q act) (allowed : CounterOp act)
    (hit : Tasks.Fire m r i j act (.running t)) (inv : Statistics r rx tx) :
    ∃ u v, Statistics t u v ∧ rx ≤ u ∧ tx ≤ v ∧ Change p worker q rx tx act u v := by
  cases hit with
  | next | host | finish | spawnNo | spawnYes | join =>
    exact ⟨rx,tx,⟨inv.fresh,inv.cell,inv.valid⟩,Int.le_refl _,Int.le_refl _,.keep (by intro _ _ h;cases h)⟩
  | intoInner => contradiction
  | newCell =>
    refine ⟨rx,tx,⟨Nat.lt_succ_of_lt inv.fresh,?_,inv.valid⟩,Int.le_refl _,Int.le_refl _,
      .keep (by intro _ _ h;cases h)⟩
    simp [Tasks.Table.push,Tasks.Table.put,Nat.ne_of_lt inv.fresh,inv.cell]
  | @atomic id ty op old found =>
    have apart : 1 ≠ id := by
      intro same
      subst id
      rw [inv.cell] at found
      cases found
    refine ⟨rx,tx,⟨inv.fresh,?_,inv.valid⟩,Int.le_refl _,Int.le_refl _,.keep (by intro _ _ h;cases h)⟩
    simp [Tasks.Pool.replaceCell,Tasks.Pool.resume,Tasks.Table.put,apart,inv.cell]
  | @withLock id ty c old oracle after result found ran =>
    by_cases here : 1 = id
    · subst id
      obtain ⟨rfl,n,d,x,y,ticks,read,index,got,put,hx,hy,rfl,update,valid,inc,out⟩ :=
        recordStep origin inv
      rw [inv.cell] at found
      cases found
      change Continuous.pay p (Mutex.Accept.Nested.After.PostCount.allowance worker d.node)
        d.request (stats rx tx) = _ at ran
      rw [update.paid] at ran
      cases ran
      refine ⟨_,_,⟨inv.fresh,?_,valid⟩,inc,out,.write read index got put hx hy update⟩
      simp [Tasks.Pool.replaceCell,Tasks.Table.put,recValue]
    refine ⟨rx,tx,⟨inv.fresh,?_,inv.valid⟩,Int.le_refl _,Int.le_refl _,.keep (by simp [Ne.symm here])⟩
    simp [Tasks.Pool.replaceCell,Tasks.Pool.resume,Tasks.Table.put,here,inv.cell]


#print axioms statsFire
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
