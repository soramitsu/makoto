import HostMixedWrapRenewBudget

/-! The raw mutex publication is neither a listener accept nor
    a shared copy. At the exact clock boundary the installed
    service executes that same wrapper with its own allocation bit. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Renew
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Mutex.Accept
variable {mode : OptionStep.Mode} {p : Schema.Program} {f g w : Schema.Func}
    {req service : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Plan} {addr : Int} {cap : Nat} {y : Trial emptyObs} {j : Constructor.Request}
    {minimum slice level n k : Nat} {worker b u : Raw.Budget} {o : Heap.Oracle}
    {a : Mutex.Start} {t : Mutex.Table}

theorem bypass (top : current a = some Constructor.Echo.mu.site) (base : Mutex.Machine) :
    (Listener.listener p level minimum slice base).dispatch a = base.dispatch a := by
  have read := Constructor.fetched top
  have pos : Raw.Full.place Raw.machine a.ctrl.live.stack = 13 := read.site
  have no : Listener.sample p level a = none := by
    cases hit : Listener.sample p level a with
    | none => rfl
    | some result =>
      obtain ⟨again,z,x⟩ := result
      obtain ⟨_,⟨f,_,ran⟩,_⟩ := Listener.sampled hit
      unfold Listener.path at ran
      split at ran <;>
        simp [setupSites,List.cons_append,runPathAt,pos,Option.bind_eq_some_iff,Calls.guarded] at ran
  have copy : sharedCopy a = false := by
    obtain ⟨w,tail,loc,next,stack,site⟩ := read.reads
    simp only [sharedCopy,stack,site]
    rfl
  rw [Listener.listener,Listener.original a (.inr no)]
  simp [Listener.offer,copy]

theorem dispatch (wrap : wrapper p b a = some Constructor.Echo.mu)
    (short : req.budget.steps ≤ a.ctrl.ticks) (wide : 0 < slice)
    (depth : b.depth = service.budget.depth)
    (bit : service.oracle a.data.next = o a.data.next) :
    let d := serving p service level minimum slice worker mode
    (machine p req.budget req.oracle d).dispatch a =
      .next (Constructor.result p b a Constructor.Echo.mu o) := by
  intro d
  rw [Counter.Renew.unpaid short]
  unfold d serving
  have top := (Constructor.verified wrap).fetched
  have read := Constructor.fetched top
  have pos : Raw.Full.place Raw.machine a.ctrl.live.stack = 13 := read.site
  have copy : sharedCopy a = false := by
    obtain ⟨w,tail,loc,next,stack,site⟩ := read.reads
    simp only [sharedCopy,stack,site]
    rfl
  rw [OptionStep.routed mode (bypass top _) (by omega) (by omega) copy]
  let input := Entry.recap service (Clock.allowedUntil minimum slice a)
  change (Clock.checkedMachine p input worker).dispatch a = _
  exact Counter.Renew.publish (u := input.budget) wrap depth
    (Counter.Renew.renewed wide minimum a) bit _

theorem publication (h : Context p req r x q addr cap) (ok : acceptsOption p = true)
    (filled : Filled p r x y) (time : (position r x q y).ticks < req.budget.steps)
    (short : req.budget.steps ≤ (position r x q y).ticks+1)
    (mk : make p req.budget (node req r x q addr y) = some j) (wide : 0 < slice)
    (depth : req.budget.depth = service.budget.depth) :
    let z := reference req service (position r x q y).ticks
    let a := node z r x q addr y
    let d := serving p service level minimum slice worker mode
    (machine p req.budget req.oracle d).dispatch (registered p z.budget a j 1) =
      .next (publishedAt p z a j) := by
  intro z a d
  have valid : Context p z r x q addr cap := context h _ _
  have seen : make p z.budget a = some j := (funded mk time service).1
  obtain ⟨which,cell⟩ := slot h ok filled time mk
  have large : (position r x q y).ticks+2+3+1 < z.budget.steps :=
    clock req service (position r x q y).ticks
  have wrapped := FirstWrap.packed valid (sites valid ok).1 seen which cell (by omega)
  have late : req.budget.steps ≤ (registered p z.budget a j 1).ctrl.ticks := by
    obtain ⟨_,_,call,_⟩ := (Constructor.prepared seen).source
    change req.budget.steps ≤ (Constructor.next p z.budget a).ticks
    rw [call.tick]
    exact short
  exact dispatch wrapped late wide depth (bits req service (position r x q y).ticks).1.symm

#print axioms bypass
#print axioms dispatch
#print axioms publication
end Reader.Limit.Decision.FirstWrap.Renew
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
