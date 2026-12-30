import HostMixedShutdownPublicationShallow

/-! Expose one common publication contract for two-frame and deeper callers.
    The allocator reads the actual caller budget in both branches. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Listener.Configured (time)
open Mutex.Accept.Continuous
variable {p : Schema.Program} {level minimum slice : Nat} {worker caller : Raw.Budget}
    {o : Heap.Oracle} {v : Mutex.Start} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs}

namespace Publication
open Mutex.Accept
open Passage (parkPC retryPC)
variable {f g w : Func} {body : Raw.Block} {fd : Int}
    {cap total n added now : Nat} {j u : Signal.Joint} {k : Signal.Choice}
    {a : Mutex.Start} {xs : List Nat} {ks : List Turn}
    {s t r₀ : Mutex.Table} {d : Raw.Budget}
    {req : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Decision.Plan} {addr : Int} {y : Trial emptyObs} {job : Constructor.Request}

def reader (req : HostBox.Request emptyObs) :=
  if req.budget.depth = 2 then Shallow.tall req else req

def listener (req : HostBox.Request emptyObs) (r : Sample emptyObs) (x : Second emptyObs)
    (q : Decision.Plan) (addr : Int) (y : Trial emptyObs) :=
  if req.budget.depth = 2 then Shallow.startNode req r x q addr y else node req r x q addr y

structure Prefix (p : Schema.Program) (req service : HostBox.Request emptyObs)
    (level minimum slice : Nat) (worker : Raw.Budget)
    (v : Mutex.Start) (job : Constructor.Request) (body : Raw.Block) (fd : Int) (cap : Nat) : Prop where
  path :
    let m := model p req service level minimum slice worker
    if granted req service v then
      Chain p worker m (freshTable v) 6 (Counter.launch v job body)
    else Refused p worker m (freshTable v) (cutoff req service v)
  runtime :
    Runtime p req (serving p service level minimum slice worker .resuming) (.handoff v) ↔
      Both.required req service (model p req service level minimum slice worker) v job body
  route : ∀ n, Passage.enough fd cap n 0 v.data.host.tape = true →
    Passage.RouteBound p (model p req service level minimum slice worker)
      (Counter.parentAt v job body) (5*n+2)

theorem counterOK (ok : Passage.checked p worker slice = true) : Counter.checked p = true := by
  simp only [Passage.checked,Capacity.ready,Capacity.checked,Bool.and_eq_true] at ok
  exact ok.1.1.1.1.1.1.1.1.1.1.1.1

theorem opening (ctx : Context p (reader req) r x q addr cap)
    (ok : Passage.checked p worker slice = true) (lower : Minimum.checked p = true)
    (id : req.fid = 10) (depth : req.budget.depth = service.budget.depth)
    (good : 0 ≤ descriptor x addr) (filled : Filled p r x y)
    (time : (position r x q y).ticks < req.budget.steps) :
    let v := listener req r x q addr y
    ∃ job, make p req.budget v = some job ∧
      Prefix p req service level minimum slice worker v job (Decision.code r x q)
        (descriptor x addr) cap := by
  have check := counterOK ok
  obtain ⟨_,_,shape⟩ := Counter.layoutOK ctx check
  have verified := (FirstWrap.shape ctx (FirstWrap.sites ctx shape.options).1).1
  obtain ⟨_,src,_,_⟩ := Passage.observed ctx ok
  have wide : 3 ≤ slice := Nat.le_trans (by decide : 3 ≤ 14) src.wide
  by_cases two : req.budget.depth = 2
  · simp only [reader,listener,if_pos two] at ctx ⊢
    obtain ⟨job,seen,_⟩ := Decision.made ctx verified filled time
    have mk : make p req.budget (Shallow.startNode req r x q addr y) = some job :=
      (Shallow.same two).trans seen
    have valid := Shallow.Choice.context ctx service (position r x q y).ticks
    obtain ⟨_,_,layout⟩ := Counter.layoutOK valid check
    refine ⟨job,mk,?_,?_,?_⟩
    · exact lowered (minimum := minimum) (level := level) (worker := worker)
        (z := Shallow.Choice.funded req service (position r x q y).ticks)
        (Shallow.Choice.funding time two depth) valid layout filled
        (Shallow.Choice.reference two mk service) wide
    · exact Shallow.Choice.reduced ctx check id two filled time mk wide depth
    · exact fun _ enough => afterLower ctx ok lower good filled two mk enough
  simp only [reader,listener,if_neg two] at ctx ⊢
  obtain ⟨job,mk,_⟩ := Decision.made ctx verified filled time
  exact ⟨job,mk,issued ctx check filled mk wide depth,
    Both.schedule ctx check id filled time mk wide depth,
    fun _ enough => Passage.afterSetup ctx ok lower good filled mk enough⟩

#print axioms counterOK
#print axioms opening
end Publication
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
