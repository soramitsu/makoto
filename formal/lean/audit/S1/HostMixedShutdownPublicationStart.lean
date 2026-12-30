import HostMixedShutdownPublicationReaders

/-! Only a nonnegative descriptor and a funded reader can reach the
    handoff. Recover the exact node, caller depth and source witnesses
    from the actual dispatcher for every input and allocator oracle. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
variable {p : Schema.Program} {level minimum slice : Nat} {worker caller : Raw.Budget}
    {o : Heap.Oracle} {v : Mutex.Start} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs}

namespace TracePrefix
open Mutex.Accept
variable {f g w : Func} {body : Raw.Block} {fd : Int}
    {n : Nat}
    {req : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Decision.Plan} {addr : Int} {y : Trial emptyObs} {job : Constructor.Request}

variable {P : Mutex.Start → Prop} {b : Raw.Budget} {z : Raw.Config Raw.Window}
    {t : HostBox.Memory emptyObs} {cap : Nat} {bs : List UInt8}

open FirstWrap.Counter.Capacity.Polling.Shutdown.Joint.Publication (reader listener)

theorem evaluated (ok : Shallow.checked p = true)
    (id : req.fid = 10) (args : req.args = [])
    (h : Context p (reader req) r x q addr cap)
    (good : 0 ≤ descriptor x addr) (filled : Filled p r x y) :
    Covers P (Dispatch.start p req) ↔
    (Limit.cost r x + cost y < req.fuel → (position r x q y).ticks < req.budget.steps →
      (req.budget.depth = 2 → Shallow.permits p req r x q y = true) →
      P (FirstWrap.Counter.Capacity.Polling.Shutdown.Joint.Publication.listener req r x q addr y)) := by
  have verified := (Shallow.facts ok).1
  have stats := (required verified).1
  by_cases two : req.budget.depth = 2
  · simp only [reader,FirstWrap.Counter.Capacity.Polling.Shutdown.Joint.Publication.listener,
      two,if_true,true_implies] at h ⊢
    rw [summonLower h id args two ok (arrived (req := Shallow.tall req) h stats good filled) rfl late]
    refine forall_congr' fun fuel => forall_congr' fun time => forall_congr' fun _ => ?_
    cases count : req.fuel-(Limit.cost r x+cost y) with
    | zero => omega
    | succ n =>
      rw [Shallow.handoff h ok two filled time]
      exact Iff.rfl
  simp only [reader,FirstWrap.Counter.Capacity.Polling.Shutdown.Joint.Publication.listener,
    two,if_false,false_implies,true_implies] at h ⊢
  rw [summon h id args (arrived h stats good filled) rfl late]
  refine forall_congr' fun fuel => forall_congr' fun time => ?_
  cases count : req.fuel-(Limit.cost r x+cost y) with
  | zero => omega
  | succ n =>
    rw [handoff h verified filled time]
    exact Iff.rfl

theorem diagnostic (ok : Shallow.checked p = true)
    (id : req.fid = 10) (args : req.args = [])
    (h : Context p (reader req) r x q addr cap)
    (bad : descriptor x addr < 0) : Covers P (Dispatch.start p req) := by
  by_cases two : req.budget.depth = 2
  · simp only [reader,if_pos two] at h
    apply (summonLower h id args two ok (failedPath (req := Shallow.tall req) h bad) rfl lateExit).mpr
    intro fuel time _
    cases count : req.fuel-(Limit.cost r x+6) with
    | zero => omega
    | succ n =>
      obtain ⟨_,done,_⟩ := Shallow.diagnostic h time n
      rw [done]
      trivial
  simp only [reader,if_neg two] at h
  apply (summon h id args (failedPath h bad) rfl lateExit).mpr
  intro fuel time
  cases count : req.fuel-(Limit.cost r x+6) with
  | zero => omega
  | succ n =>
    obtain ⟨_,done,_⟩ := actualExit h time n
    rw [done]
    trivial

theorem start (source : echo bs = some p) (ok : Shallow.checked p = true)
    (id : req.fid = 10) (args : req.args = []) (depth : 1 < req.budget.depth)
    (cases : ∀ r x q addr cap, Context p (reader req) r x q addr cap →
      0 ≤ descriptor x addr → ∀ y, Filled p r x y →
      Limit.cost r x + cost y < req.fuel → (position r x q y).ticks < req.budget.steps →
      (req.budget.depth = 2 → Shallow.permits p req r x q y = true) →
      P (FirstWrap.Counter.Capacity.Polling.Shutdown.Joint.Publication.listener req r x q addr y)) :
    Covers P (Dispatch.start p req) := by
  obtain ⟨stats,basic,ready⟩ := required (Shallow.facts ok).1
  have test := (Bool.and_eq_true_iff.mp ready).1
  have first := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp test).1).1).1
  have room : 3 ≤ (reader req).budget.depth := by
    unfold reader
    split
    · change 3 ≤ req.budget.depth+1
      omega
    omega
  obtain ⟨r,ran⟩ := Reader.total source first room
  obtain ⟨x,parsed⟩ := Limit.total source test ran
  obtain ⟨q,addr,cap,h⟩ := witnesses ran parsed basic
  by_cases no : descriptor x addr < 0
  · exact diagnostic ok id args h no
  have yes : 0 ≤ descriptor x addr := by omega
  obtain ⟨_,seen,_⟩ := Transcript.checked source
  obtain ⟨_,_,_,⟨model,_⟩,_⟩ := HostReserve.VC.Package.Echo.inspected seen
  letI : Meaning := model
  obtain ⟨y,filled⟩ := construct ran x stats
  exact (evaluated ok id args h yes filled).mpr (cases r x q addr cap h yes y filled)

#print axioms evaluated
#print axioms diagnostic
#print axioms start
end TracePrefix
end Reader.Limit.Decision
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
