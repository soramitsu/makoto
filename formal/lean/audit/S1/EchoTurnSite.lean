import EchoWorkerPublishStep
import EchoInnerPaths
import EchoHandoffClear

/-! Match the two loops, receiver, lock and close to one decoded
    worker. Require genuine Usize destinations for range checks. -/
namespace Makoto.S1.HostLive.StaticFlow.Worker.Turn
open Schema Raw Full Goal
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {s t mid : Store} {m : Calls.State} {obs : Machine.Obs}
    {fd parent : Int} {n u fuel : Nat} {xs : List Int} {b : Budget} {base : Meaning}
    {w z : IOState obs} {out : EchoBuffer.Result (IOState obs)}

structure Code where
  fn : Func
  frame : Func
  sender : Func
  shift : Func
  body : EchoStart.Body
  span : Schema.Span
  head : EchoFrameCall.Spans
  inner : EchoHandoff.Inner
  j : Schema.Span
  l : Schema.Span
  bound : Nat
  point : EchoLockStep.Point
  stmt : Stmt
  a : Schema.Span
  b : Schema.Span
  c : Schema.Span
  sp : Nat → Schema.Span
  atomic : EchoCounter.Site → Stmt

structure Site (p : Schema.Program) (d : Code) : Prop where
  bridge : EchoHandoff.Bridge p d.fn d.frame d.sender d.body d.span d.head d.inner
  drain : Inner.Bundle p d.fn d.frame d.sender d.shift d.head d.j d.l d.bound
  ranges : Inner.Ranges d.fn
  exit : EchoExit.Link p d.fn d.point d.stmt d.a d.b d.c d.sp d.atomic
  body : d.point.body = d.body.code
  loop : d.point.loop = d.body.loop.raw
  exact : Exact p

def recognize (p : Schema.Program) :=
  EchoHandoff.verify p && Inner.verify p && p.fns[7]?.any (fun f =>
    EchoReceive.localType f 20 (.Int .Usize) && EchoReceive.localType f 21 (.Int .Usize))

def verify (bs : List UInt8) := (EchoReceive.decode bs).any recognize && EchoExit.verifyBytes bs

theorem certified {bs : List UInt8} (svc : together bs = true) (ok : verify bs = true) :
    ∃ p, (∀ q, Represents bs q ↔ q = p) ∧ ∃ d, Site p d := by
  obtain ⟨p,same,service,exact⟩ := complete svc
  obtain ⟨read,exit⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨q,index,recog⟩ := (Option.any_eq_true ..).mp read
  have decoded : decodeAll bs = some q := by
    simpa only [EchoReceive.decode,decodeAll,decodeAt,packQuickEq] using index
  have eq := (same q).mp (represents decoded)
  subst q
  obtain ⟨r,z0,x,stmt,a,b,c,sp,atomic,_,id,link⟩ := EchoExit.checked exit
  have eq := (same r).mp ((id r).mpr rfl)
  subst r
  simp only [recognize,Bool.and_eq_true,Option.any_eq_true] at recog
  obtain ⟨⟨hand,inside⟩,f,fn,low,high⟩ := recog
  obtain ⟨z1,frame,sender,body,span,head,inner,h⟩ := EchoHandoff.verified hand
  obtain ⟨z2,z3,z4,shift,_,j,l,bound,run⟩ := Inner.checked service inside
  have eq := Option.some.inj (fn.symm.trans link.lock.fn)
  subst z0
  have eq := Option.some.inj (fn.symm.trans h.worker.receive.worker)
  subst z1
  have eq := Option.some.inj (fn.symm.trans run.head.worker)
  subst z2
  have eq := Option.some.inj (h.call.access.frameFn.symm.trans run.head.access.frameFn)
  subst z3
  have eq := Option.some.inj (h.call.access.sendFn.symm.trans run.head.access.sendFn)
  subst z4
  simp only [EchoReceive.localType,Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at low high
  obtain ⟨_,lo,_,loTy⟩ := low
  obtain ⟨_,hi,_,hiTy⟩ := high
  have place := link.lock.place
  rw [EchoLockStep.position,h.worker.body] at place
  have point : some (EchoLockStep.Point.mk body.code body.loop.raw) = some x := place
  cases point
  exact ⟨_,same,⟨f,frame,sender,shift,body,span,head,inner,j,l,bound,⟨body.code,body.loop.raw⟩,stmt,a,b,c,sp,atomic⟩,
    h,⟨service,run.start,h.call,run.write,run.report,run.ordinary,run.signature,run.guarantee⟩,
    ⟨⟨_,lo,loTy⟩,⟨_,hi,hiTy⟩⟩,link,rfl,rfl,exact⟩

#print axioms certified
end Makoto.S1.HostLive.StaticFlow.Worker.Turn
