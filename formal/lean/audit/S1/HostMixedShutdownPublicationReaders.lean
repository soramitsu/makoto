import HostMixedShutdownPublicationCross

/-! Lift both readers to the source dispatcher, allowing any predicate
    of the resulting handoff. Neither case assumes a scheduler step. -/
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

theorem summon (h : Context p req r x q addr cap) (id : req.fid = 10) (args : req.args = [])
    (tail : Live Raw.machine (engine emptyObs req.oracle) p r.parent b n
      (Limit.listener r x) (final req r x) z t)
    (depth : b.depth = r.budget.depth+1)
    (next : req.budget.steps ≤ z.ticks → spent Raw.machine req.budget z = true) :
    Covers P (Dispatch.start p req) ↔
    (Limit.cost r x + n < req.fuel → z.ticks < req.budget.steps →
      Covers P (Dispatch.eval p r.parent req.budget req.oracle
        (req.fuel-(Limit.cost r x+n)) z t)) := by
  let u : Raw.Budget := ⟨z.ticks+1,req.budget.depth⟩
  have test := (Bool.and_eq_true_iff.mp h.ready).1
  have outer := (Limit.layout h.first test).1
  simp only [Reader.checks,Bool.and_eq_true,h.first.shape.caller,Option.any_some] at outer
  have run := h.first
  have initial := Reader.called (req := req) outer.1.1 run.shape outer.2.1 id
    run.depth run.deep run.child run.run run.word r.site r.span r.rest
  have startEq : Raw.Nesting.resume (Reader.saved r.site r.span r.rest)
      r.answer.state.ticks = startAt r x := by
    rw [h.second.tail]
    rfl
  rw [startEq] at initial
  have enough : (Limit.listener r x).ticks < u.steps := Nat.lt_succ_of_le (beforeEnd tail)
  have mid : (returned r x).ticks < u.steps := Nat.lt_trans (Nat.lt_succ_self _) enough
  have start : (startAt r x).ticks < u.steps := by
    change (startAt r x).ticks+1+1+x.answer.state.ticks < u.steps at mid
    omega
  have first := Shallow.retime initial start run.depth
  have second := Shallow.retime (Limit.path run test h.second) mid run.depth
  have last := Shallow.retime (Limit.last run test h.second) enough run.depth
  have both := concatenate (concatenate first second) last
  have rest := Shallow.retime (u := u) tail (Nat.lt_succ_self _) (run.depth.trans depth.symm)
  have full := concatenate both rest
  have live : req.budget.depth ≠ 0 := by rw [run.depth];omega
  have slot : p.fns[req.fid]? = some r.parent := id.symm ▸ run.shape.caller
  have begin : Raw.beginAt Raw.machine p req.fid = some (cursor r.site r.span r.rest) := by
    simp [Raw.beginAt,id,run.shape.caller,run.parent,cursor]
  have prepared : Calls.prepare p r.parent req.args = some r.frame := args.symm ▸ run.shape.ready
  simp only [Dispatch.start,live,if_false,slot,begin,prepared]
  rw [show Limit.cost r x+n = n+(1+(x.answer.choices.length+2+(r.answer.choices.length+1))) by
    unfold Limit.cost; omega]
  exact cross full rfl next

open Shallow (tall beginAt boot ample)

theorem summonLower (h : Context p (tall req) r x q addr cap) (id : req.fid = 10)
    (args : req.args = []) (two : req.budget.depth = 2) (ok : Shallow.checked p = true)
    (tail : Live Raw.machine (engine emptyObs req.oracle) p r.parent b n
      (Limit.listener r x) (final (tall req) r x) z t)
    (depth : b.depth = r.budget.depth+1)
    (next : req.budget.steps ≤ z.ticks → spent Raw.machine req.budget z = true) :
    Covers P (Dispatch.start p req) ↔
    (Limit.cost r x + n < req.fuel → z.ticks < req.budget.steps →
      Shallow.fits p r.parent (ample req z) req.oracle (Limit.cost r x+n) (beginAt r) (boot req r) = true →
      Covers P (Dispatch.eval p r.parent req.budget req.oracle
        (req.fuel-(Limit.cost r x+n)) z (Shallow.lower t))) := by
  have full := Shallow.joined h id depth tail
  have run := h.first
  have live : req.budget.depth ≠ 0 := by omega
  have slot : p.fns[req.fid]? = some r.parent := id.symm ▸ run.shape.caller
  have begin : Raw.beginAt Raw.machine p req.fid = some (beginAt r) := by
    simp [Raw.beginAt,id,run.shape.caller,run.parent,beginAt,cursor]
  have prep : Calls.prepare p r.parent req.args = some r.frame := args.symm ▸ run.shape.ready
  have openStack : Shallow.room (boot req r) ≠ 0 := by
    change req.budget.depth+1-1 ≠ 0
    omega
  have sync : Calls.Synced req.budget (beginAt r) (Shallow.lower (boot req r)).host.calls := by
    rw [Shallow.initial]
    exact ⟨rfl,by change req.budget.depth-1+0+1 = req.budget.depth;omega,
      rfl,by simp [beginAt,cursor]⟩
  simp only [Dispatch.start,live,if_false,slot,begin,prep]
  rw [← Shallow.initial req r]
  exact crossLower ok rfl full openStack sync next

#print axioms summon
#print axioms summonLower
end TracePrefix
end Reader.Limit.Decision
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
