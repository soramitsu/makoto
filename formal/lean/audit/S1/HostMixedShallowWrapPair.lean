import HostMixedShallowWrapSite

/-! At two frames use the existing source check for the tall wrapper.
    Both oracle answers are allowed. The lower execution publishes the
    same option and preserves the smaller stack allowance. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader
variable {p : Schema.Program} {obs : Machine.Obs} {f g : Schema.Func}
    {b u : Raw.Budget} {c z : Raw.Config Raw.Window}
    {s : Machine.Memory obs} {o : Heap.Oracle} {n k : Nat}
    {up : Calls.Nest.Parent} {m : Calls.State}
    {d : Machine.Change obs} {out : Machine.Nest.AnswerOf Raw.Window obs}

namespace Limit
variable {bs : List UInt8} {req : HostBox.Request obs} {r : Sample obs}

namespace Decision
open EchoParent (FailureSpans listenSite status)
open EchoReceive (putOther numberLive numberFree bitLive bitFree)
variable {x : Second obs} {s₀ : Store} {fd : Int} {i : Nat} {t : Schema.Ty}
    {v : Raw.Full.Value}
variable {q : Plan} {addr : Int} {cap : Nat}
variable {y : Trial obs}

namespace Shallow
open HostReserve.VC.Depth (boost)
variable {l t : HostBox.Memory obs} {a : HostBox.Change obs}
    {j : Constructor.Request} {rest : Driver obs}

namespace Wrap
open Offset.Alone
variable {a₀ : Node obs}

theorem sameWrapper (two : req.budget.depth = 2)
    (mk : make p req.budget (startNode req r x q addr y) = some j) :
    wrapper p req.budget (registered p req.budget (startNode req r x q addr y) j 1) =
      wrapper p (tall req).budget (registered p (tall req).budget
        (node (tall req) r x q addr y) j 1) := by
  rw [Shallow.same two] at mk
  exact wrapperEq (u := req.budget) mk rfl (by change 0 < req.budget.depth;omega) 1

theorem packed (h : Context p (tall req) r x q addr cap) (ok : FirstWrap.checked p = true)
    (two : req.budget.depth = 2) (filled : Filled p r x y)
    (mk : make p req.budget (startNode req r x q addr y) = some j)
    (paid : (position r x q y).ticks+1 < req.budget.steps) :
    wrapper p req.budget (registered p req.budget (startNode req r x q addr y) j 1) =
      some Constructor.Echo.mu := by
  rw [sameWrapper two mk]
  rw [Shallow.same two] at mk
  have time : (position r x q y).ticks < (tall req).budget.steps :=
    Nat.lt_trans (Nat.lt_succ_self _) paid
  obtain ⟨_,seen,which,cell⟩ := made h (FirstWrap.shape h ok).1 filled time
  cases Option.some.inj (seen.symm.trans mk)
  exact FirstWrap.packed h ok seen which cell paid

theorem registeredPair (h : Context p (tall req) r x q addr cap)
    (ok : FirstWrap.checked p = true) (two : req.budget.depth = 2)
    (filled : Filled p r x y) (paid : (position r x q y).ticks+1 < req.budget.steps)
    (d : Driver obs) :
    let a := startNode req r x q addr y
    ∃ j : Constructor.Request, j.atSite = instruction ∧ j.cell = ⟨.mutex,2,EchoLock.stats 0 0⟩ ∧
      Constructor.Pair p req.budget (machine p req.budget req.oracle d)
        (freshTable a) 1 10 a j Constructor.Echo.mu req.oracle := by
  have time : (position r x q y).ticks < (tall req).budget.steps :=
    Nat.lt_trans (Nat.lt_succ_self _) paid
  obtain ⟨j,mk,which,cell⟩ := made h (FirstWrap.shape h ok).1 filled time
  rw [← Shallow.same two] at mk
  have live := (alone (startNode req r x q addr y)).1
  exact ⟨j,which,cell,paired live (Tasks.Table.valid_empty _) (by simp [Separate,startNode])
    mk (packed h ok two filled mk paid) (by rw [which]; rfl) req.oracle d⟩

theorem published (h : Context p (tall req) r x q addr cap) (ok : FirstWrap.checked p = true)
    (two : req.budget.depth = 2) (filled : Filled p r x y)
    (mk : make p req.budget (startNode req r x q addr y) = some j)
    (paid : (position r x q y).ticks+1 < req.budget.steps) (o : Heap.Oracle) :
    Constructor.result p req.budget
      (registered p req.budget (startNode req r x q addr y) j 1) Constructor.Echo.mu o =
    lowerNode (Constructor.result p (tall req).budget
      (registered p (tall req).budget (node (tall req) r x q addr y) j 1) Constructor.Echo.mu o) := by
  have tallWrap := (sameWrapper two mk).symm.trans (packed h ok two filled mk paid)
  obtain ⟨_,_,_,_,hit,_⟩ := (Constructor.verified tallWrap).call
  rw [Shallow.same two] at mk
  have first := registration (u := req.budget) mk rfl 1
  have second := turn (u := req.budget) hit rfl
  change registered p req.budget (startNode req r x q addr y) j 1 = _ at first
  rw [first,Constructor.result,second]
  rfl

#print axioms sameWrapper
#print axioms packed
#print axioms registeredPair
#print axioms published
end Wrap
end Shallow
end Decision
end Limit
end Reader
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
