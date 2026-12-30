import HostMixedPollingLateSlots

/-! Establish the declared shutdown slots from the initial store.
    The uncapped path performs its initial assignments in the same
    dispatch as the first read. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs grant)
open Mutex.Accept
open Listener.Configured (time send)
open EchoParent (SetupSpans Spans)
variable {p : Schema.Program} {f : Schema.Func}
    {req : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Plan} {addr : Int} {cap : Nat} {y : Trial emptyObs} {j : Constructor.Request}
    {minimum slice level n : Nat} {worker b : Raw.Budget}
    {a u v w child : Mutex.Start} {t s₀ : Mutex.Table} {z : SetupSpans}
    {body : Raw.Block} {fd : Int} {l : Raw.Loop}
    {mark : Spans} {hi lo : Schema.Span}

namespace Polling
variable {s : Store} {total : Nat} {status prior : Int} {flag : Bool}

namespace LateSlots

theorem fromParent (h : Context p req r x q addr cap) (source : Layout p r.parent (code r x q) z)
    (filled : Filled p r x y) (mk : make p req.budget (node req r x q addr y) = some j) :
    LateSlots r.parent (parentAt (node req r x q addr y) j (code r x q)) := by
  have time : (position r x q y).ticks < req.budget.steps := by
    obtain ⟨_,_,called,_⟩ := (Constructor.prepared mk).source
    exact called.room
  have which := (FirstWrap.Renew.slot h (Both.options source.counter) filled time mk).1
  obtain ⟨move,_⟩ := Decision.moved h filled
  have read := (Constructor.prepared mk).read
  rw [which] at read
  have eq : j.rest = EchoReceive.put (payload r x addr y) 7 empty :=
    (Prod.mk.inj (Option.some.inj (read.symm.trans move))).2
  intro i lo bound
  change j.rest.locals[i]? = some empty
  rw [eq]
  simp [payload,Decision.tested,stored,got,Limit.pair,Limit.result,Limit.port,Limit.before,
    Reader.receive,Reader.put,EchoReceive.put,Reader.prepared h.first.shape.ready,fresh,bound,
    show 7 ≠ i by omega,show 6 ≠ i by omega,show 5 ≠ i by omega,show 4 ≠ i by omega,
    show 3 ≠ i by omega,show 2 ≠ i by omega,show 1 ≠ i by omega,show 0 ≠ i by omega]

theorem seed (h : LateSlots f a) : LateSlots f (headerAt a body l n cap) := by
  intro i lo bound
  change (seeded (store a) cap).locals[i]? = some empty
  unfold seeded tagged assignedSlot
  split <;> simp [taskSlot,compared,EchoReceive.put,show 18 ≠ i by omega,
    show 19 ≠ i by omega,show 20 ≠ i by omega,show 21 ≠ i by omega,show 22 ≠ i by omega,
    h i lo bound]

theorem advance (here : InLoop p f body l fd cap v) (fresh : LateSlots f v)
    (loop : Raw.Retry.listener body = some l) (src : Script p f l mark) (ops : Tail f l hi lo)
    (paid : v.ctrl.ticks+socketCost cap ≤ b.steps) :
    ∃ flag w x, Listener.Configured.receive p b v = some (flag,w,x) ∧
      (Listener.Configured.discover p b f 41 v).isSome = true ∧
      LateSlots f w ∧ (flag = true → InLoop p f body l fd cap w) := by
  obtain ⟨a,s,n,first,base,live,rfl⟩ := here
  change n+socketCost cap ≤ b.steps at paid
  have bound : n+due cap+8 ≤ b.steps := by
    unfold due
    unfold socketCost at paid
    split <;> split at paid <;> omega
  have slots (i : Nat) (lo : 44 ≤ i) (size : i < f.locals.length) :
      (signed (checked s cap) (answer a fd)).locals[i]? = some empty :=
    (highResult s cap _ i (by omega)).trans (fresh i lo size)
  by_cases fail : answer a fd < 0
  · obtain ⟨hit,path,caller,next⟩ :=
      errorResult base live loop src fail (by omega : n+due cap+5 ≤ b.steps) first
    exact ⟨_,_,_,hit,Option.isSome_iff_exists.mpr ⟨_,path⟩,
      slots,fun _ => ⟨_,_,_,_,caller,next,rfl⟩⟩
  obtain ⟨hit,path,_⟩ := socketResult base live loop src ops (Int.not_lt.mp fail) bound first
  refine ⟨_,_,_,hit,Option.isSome_iff_exists.mpr ⟨_,path⟩,?_,by intro h; contradiction⟩
  intro i lo size
  change (counted (signed (checked s cap) (answer a fd))).locals[i]? = some empty
  simp [counted,bumped,room,EchoReceive.put,show 22 ≠ i by omega,show 30 ≠ i by omega,
    show 29 ≠ i by omega,slots i lo size]

def Prepared (p : Schema.Program) (f : Func) (body : Raw.Block) (l : Raw.Loop)
    (fd : Int) (cap level minimum slice : Nat) (v : Mutex.Start) :=
  ∀ flag w x, Response.attempt p level minimum slice v = some (flag,w,x) →
    LateSlots f w ∧ (flag = true → InLoop p f body l fd cap w)

theorem prepared (here : InLoop p f body l fd cap v) (fresh : LateSlots f v)
    (loop : Raw.Retry.listener body = some l) (src : Script p f l mark) (ops : Tail f l hi lo)
    (wide : 14 ≤ slice) : Prepared p f body l fd cap level minimum slice v := by
  have cost : socketCost cap ≤ slice := by unfold socketCost; split <;> omega
  have paid : v.ctrl.ticks+socketCost cap ≤ (time level minimum slice v).steps :=
    Nat.le_trans (Nat.add_le_add_left cost _) (Nat.le_max_right _ _)
  obtain ⟨_,_,_,hit,_,after⟩ := advance here fresh loop src ops paid
  intro flag w x read
  cases Option.some.inj (read.symm.trans hit)
  exact after

theorem initial (h : Context p req r x q addr cap) (ok : ready p = true)
    (listener : 0 ≤ descriptor x addr) (filled : Filled p r x y)
    (mk : make p req.budget (node req r x q addr y) = some j)
    (source : Layout p r.parent (code r x q) z) (loop : Raw.Retry.listener (code r x q) = some l)
    (src : Script p r.parent l mark) (ops : Tail r.parent l hi lo) (wide : 19 ≤ slice) :
    let a := parentAt (node req r x q addr y) j (code r x q)
    let v := headerAt a (code r x q) l a.ctrl.ticks cap
    Prepared p r.parent (code r x q) l (descriptor x addr) cap level minimum slice
      (if cap = 0 then a else v) := by
  intro a v
  obtain ⟨base,live,_⟩ := Capacity.start h source listener filled mk
  have fresh : LateSlots r.parent v := (fromParent h source filled mk).seed
  have here : InLoop p r.parent (code r x q) l (descriptor x addr) cap v :=
    ⟨a,_,_,true,base,Empty.initial live source,rfl⟩
  split
  next off =>
    subst cap
    have paid : v.ctrl.ticks+socketCost 0 ≤ (time level minimum slice a).steps :=
      Nat.le_trans (Nat.add_le_add_left wide _) (Nat.le_max_right _ _)
    obtain ⟨_,_,_,hit,short,after⟩ := advance here fresh loop src ops paid
    have read := uncapped h ok listener filled mk loop short hit
    intro flag w x found
    cases Option.some.inj (found.symm.trans read)
    exact after
  exact prepared here fresh loop src ops (by omega)

theorem afterRetries (root : Prepared p f body l fd cap level minimum slice a)
    (loop : Raw.Retry.listener body = some l) (src : Script p f l mark)
    (ops : Tail f l hi lo) (wide : 14 ≤ slice)
    (chain : Response.Retry p level minimum slice t a n s₀ v) :
    Prepared p f body l fd cap level minimum slice v := by
  induction chain with
  | first => exact root
  | more _ hit ih =>
    obtain ⟨fresh,valid⟩ := ih _ _ _ hit
    exact prepared (valid rfl) fresh loop src ops wide

#print axioms fromParent
#print axioms seed
#print axioms advance
#print axioms prepared
#print axioms initial
#print axioms afterRetries
end LateSlots
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
