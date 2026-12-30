import HostMixedWrapSite

/-! Check the exact SharedTryNew wrapper after the first mutex
    allocation. The second scheduler transition needs one more tick
    after registration and uses the raw handle in slot eight. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap
open Offset.Alone
variable {p : Schema.Program} {obs : Machine.Obs} {g : Schema.Func}
    {req : HostBox.Request obs} {r : Sample obs} {x : Second obs}
    {q : Plan} {addr : Int} {cap : Nat} {y : Trial obs} {j : Constructor.Request}

theorem site (h : Context p req r x q addr cap) (ok : checked p = true)
    (time : (position r x q y).ticks < req.budget.steps) (j : Constructor.Request) :
    current (registered p req.budget (node req r x q addr y) j 1) =
      some Constructor.Echo.mu.site := by
  obtain ⟨valid,pass,_⟩ := shape h ok
  simp only [current,registered,advances h valid time]
  change (do
    let (stmt,_) ← Raw.machine.fetch ⟨code r x q,10⟩
    Constructor.instruction stmt) = _
  unfold isCall at pass
  split at pass <;> try contradiction
  rename_i head
  unfold code Plan.body
  rw [head]
  rfl

theorem call (h : Context p req r x q addr cap) (ok : checked p = true)
    (made : make p req.budget (node req r x q addr y) = some j)
    (which : j.atSite = instruction)
    (paid : (position r x q y).ticks+1 < req.budget.steps)
    (loc : p.fns[34]? = some g) (emptyBody : g.body = none) :
    caller p req.budget (registered p req.budget (node req r x q addr y) j 1)
      Constructor.Echo.mu.site = some (r.parent,g) := by
  let u := registered p req.budget (node req r x q addr y) j 1
  have paid' : (position r x q y).ticks < req.budget.steps := by omega
  have free : CellStep.hole u 9 = true := by
    change (j.rest.locals[9]? == some empty && (setSlot _ j.atSite.dst _ 9).isNone) = true
    rw [which,moved h made]
    rfl
  have fit : Calls.shape p u.data.host.calls = true := ((Constructor.prepared made).atSlot 1).2.2.1
  have ctrl : u.ctrl = atMain r x q 10 ((position r x q y).ticks+1) :=
    advances h (shape h ok).1 paid'
  have deep : 0 < req.budget.depth := by rw [h.first.depth];omega
  change caller p req.budget u Constructor.Echo.mu.site = _
  simp only [caller,ctrl,atMain,Constructor.Echo.mu,h.first.shape.caller,loc,Option.bind_eq_bind,
    Option.bind_some,paid,decide_true,emptyBody,Option.isNone_none,h.first.shape.parent,fit,free]
  change (do
    guard (true && 0 < req.budget.depth && (10 : Nat) == 10 && true && (0 : Nat) == 0 &&
      !([] : List Nat).contains 9 && 0 ≤ 9 && true && true)
    return (r.parent,g) : Option (Schema.Func × Schema.Func)) = _
  simp [deep,guard]

#print axioms site
#print axioms call
end Reader.Limit.Decision.FirstWrap
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
