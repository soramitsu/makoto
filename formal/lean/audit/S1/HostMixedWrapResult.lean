import HostMixedWrapCall

/-! Derive the first wrapper directly from the checked program.
    Registration preserves the allocator state. Both acceptance
    and refusal consume the same single reply in the next turn. -/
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

theorem packed (h : Context p req r x q addr cap) (ok : checked p = true)
    (made : make p req.budget (node req r x q addr y) = some j)
    (which : j.atSite = instruction) (cell : j.cell = ⟨.mutex,2,EchoLock.stats 0 0⟩)
    (paid : (position r x q y).ticks+1 < req.budget.steps) :
    wrapper p req.budget (registered p req.budget (node req r x q addr y) j 1) =
      some Constructor.Echo.mu := by
  let u := registered p req.budget (node req r x q addr y) j 1
  obtain ⟨valid,_,g,loc,layout⟩ := shape h ok
  simp only [layoutOK,Bool.and_eq_true,Option.isNone_iff_eq_none] at layout
  obtain ⟨⟨⟨⟨_,body⟩,effect⟩,dst⟩,matchOp⟩ := layout
  obtain ⟨_,_,_,src⟩ := selected h valid
  simp only [target,Bool.and_eq_true,Option.any_eq_true,decide_eq_true_eq] at src
  obtain ⟨⟨⟨⟨_,decl,slot,plain,ty⟩,_⟩,_⟩,_⟩ := src
  have top : current u = some Constructor.Echo.mu.site :=
    site h ok (y := y) (by omega) j
  have fn := call h ok made which paid loc body
  have holds := (Constructor.prepared made).atSlot 1
  rw [which] at holds
  have handleAt : u.aux 8 = some (.mutex 1) := by
    have same : u.aux 8 = some (SharedCells.raw (ticket j 1)) := holds.1
    rw [same,ticket,cell]
    rfl
  have blank : (store u).locals[8]? = some empty := holds.2.1
  have unused : u.data.host.calls.live.views.contains 8 = false := rfl
  change caller p req.budget u Constructor.Echo.mu.site = _ at fn
  change wrapper p req.budget u = _
  simp only [wrapper,top,fn,Option.bind_eq_bind,Option.bind_some]
  simp only [Constructor.Echo.mu,slot,handleAt,ty,handle,Option.bind_some,plain,unused,effect,
    blank,dst,matchOp,guard]
  rfl

theorem registeredPair (h : Context p req r x q addr cap) (ok : checked p = true)
    (filled : Filled p r x y) (paid : (position r x q y).ticks+1 < req.budget.steps)
    (d : Driver obs) :
    let a := node req r x q addr y
    ∃ j : Constructor.Request, j.atSite = instruction ∧ j.cell = ⟨.mutex,2,EchoLock.stats 0 0⟩ ∧
      Constructor.Pair p req.budget (machine p req.budget req.oracle d)
        (freshTable a) 1 10 a j Constructor.Echo.mu req.oracle := by
  obtain ⟨j,mk,which,cell⟩ := made h (shape h ok).1 filled (by omega)
  have live := (alone (node req r x q addr y)).1
  exact ⟨j,which,cell,paired live (Tasks.Table.valid_empty _) (by simp [Separate,node])
    mk (packed h ok mk which cell paid) (by rw [which]; rfl) req.oracle d⟩

#print axioms packed
#print axioms registeredPair
end Reader.Limit.Decision.FirstWrap
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
