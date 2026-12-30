import HostMixedCounterReady
import HostMixedWrapClock

/-! Give the two counter actions a common reference clock. If the
    caller cannot fund the second publication, only its answer at the
    second cursor comes from the renewable service. Its first answer
    and all earlier entry and configuration state remain unchanged. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Renew
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Mutex.Accept
variable {p : Schema.Program} {f g w : Schema.Func}
    {req service : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Plan} {addr : Int} {cap : Nat} {y : Trial emptyObs} {j : Constructor.Request}
    {minimum slice level n k : Nat} {worker b u : Raw.Budget} {o : Heap.Oracle}
    {a : Mutex.Start} {t : Mutex.Table}

def funded (req service : HostBox.Request emptyObs) (n : Nat) :=
  {req with
    budget := {req.budget with steps := max req.budget.steps (n+7)}
    oracle := fun i =>
      if i = req.next+1 ∧ req.budget.steps ≤ n+6 then service.oracle i else req.oracle i}

theorem clock (req service : HostBox.Request emptyObs) (n : Nat) :
    n+2+3+1 < (funded req service n).budget.steps := by
  change n+2+3+1 < max req.budget.steps (n+7)
  omega

theorem firstBit (req service : HostBox.Request emptyObs) (n : Nat) :
    (funded req service n).oracle req.next = req.oracle req.next := by simp [funded]

theorem secondBit (req service : HostBox.Request emptyObs) (n : Nat) :
    (funded req service n).oracle (req.next+1) =
      if n+6 < req.budget.steps then req.oracle (req.next+1)
      else service.oracle (req.next+1) := by
  by_cases yes : n+6 < req.budget.steps
  · simp [funded,yes,Nat.not_le.mpr yes]
  simp [funded,yes,Nat.le_of_not_gt yes]

theorem context (h : Context p req r x q addr cap) (service : HostBox.Request emptyObs) (n : Nat) :
    Context p (funded req service n) r x q addr cap := by
  have run := h.first
  exact ⟨h.toShape,⟨run.shape,run.parent,run.child,run.depth,run.deep,run.run,run.word⟩,
    h.second,h.frame⟩

theorem answer {o' : Heap.Oracle} {wrap : Constructor.Wrap}
    (eq : o a.data.next = o' a.data.next) :
    Constructor.result p b a wrap o = Constructor.result p b a wrap o' := by
  simp only [Constructor.result,published,eq]

theorem sameFirst (mk : make p req.budget (node req r x q addr y) = some j)
    (room : (position r x q y).ticks+1 < req.budget.steps)
    (service : HostBox.Request emptyObs) (n : Nat) :
    let z := funded req service n
    let v := node req r x q addr y
    make p z.budget (node z r x q addr y) = some j ∧
      publishedAt p z v j = publishedAt p req v j ∧
      FirstWrap.resume p z v j = FirstWrap.resume p req v j := by
  intro z v
  have enough : v.ctrl.ticks+1 < z.budget.steps :=
    Nat.lt_of_lt_of_le room (Nat.le_max_left _ _)
  have paid : v.ctrl.ticks+1 < req.budget.steps := room
  have initial := Clock.sameMake (q := v) (b := req.budget) (budget := z.budget)
    (by omega) (by omega) rfl p j 1
  let u := registered p req.budget v j 1
  have ticks : u.ctrl.ticks = v.ctrl.ticks+1 := by
    obtain ⟨_,_,called,_⟩ := (Constructor.prepared mk).source
    exact called.tick
  have changed := (Clock.sameWrapper (q := u) (b := req.budget) (budget := z.budget)
    (by omega) (by omega) rfl p Constructor.Echo.mu z.oracle).2
  have same : Constructor.result p z.budget u Constructor.Echo.mu z.oracle =
      Constructor.result p req.budget u Constructor.Echo.mu req.oracle :=
    changed.trans (answer (firstBit req service n))
  refine ⟨initial.1.trans mk,?_,?_⟩
  · rw [publishedAt,initial.2]
    exact same
  rw [FirstWrap.resume,FirstWrap.resume,if_pos enough,if_pos paid]
  have idx : (freshTable v).cells.next = 1 := rfl
  simp only [Constructor.second,update,idx,initial.2,show registered p req.budget v j 1 = u from rfl,
    same]

#print axioms clock
#print axioms firstBit
#print axioms secondBit
#print axioms context
#print axioms answer
#print axioms sameFirst
end Reader.Limit.Decision.FirstWrap.Counter.Renew
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
