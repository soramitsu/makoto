import HostMixedCeilings

/-! A successful constructor and its option consumption cannot read
    the allocation oracle. Only the publication between them can limit
    the checked prefix. Its turn is exactly one tick after creation. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 8192


namespace Startup.Offset
open HostReserve.VC.Package.Echo.Parent (root emptyObs)
open Tasks.Transport (Agrees action)
variable {p : Schema.Program} {f : Func} {bs : List UInt8} {b : Raw.Budget}
    {q u : Mutex.Start} {k n : Nat} {o : Heap.Oracle} {m d : Mutex.Machine}
    {a : HostBox.Request emptyObs} {s : Clock.Setup} {worker : Raw.Budget}


namespace Answers
variable {r : Mutex.Table} {o u : Heap.Oracle} {i tag : Nat} {w : Wrap}
    {start x z : PoolState emptyObs} {rest : Mutex.Machine}


variable {v z dest : Mutex.Start} {req : Request} {depth : Nat}

theorem unasked (noneAt : current q = none) :
    bound p depth o rest q = none := by
  simp [bound,readyAt,wrapper,noneAt]

theorem notWrapped (made : make p b q = some req) :
    wrapper p b q = none := by
  cases hit : wrapper p b q with
  | none => rfl
  | some y =>
    have impossible := exclusive (verified hit)
    rw [made] at impossible
    contradiction

theorem created (made : make p b q = some req) :
    bound p b.depth o rest q = none := by
  obtain ⟨_,_,call,_⟩ := (prepared made).source
  have mk := (Clock.sameMake (budget := earliest b.depth q) call.room (Nat.lt_succ_self _)
    rfl p req 0).1.trans made
  simp [bound,readyAt,notWrapped mk]

theorem issueAt (made : make p b q = some req) (i : Nat) :
    (registered p b q req i).ctrl.ticks = q.ctrl.ticks+1 := by
  obtain ⟨_,_,call,_⟩ := (prepared made).source
  exact call.tick

theorem three (made : make p b q = some req)
    (create : m.dispatch q = .newCell req.cell (registered p b q req))
    (last : registered p b q req r.cells.next = v)
    (send : m.dispatch v = .next z) (noneAt : current z = none)
    (consume : m.dispatch z = .next dest) (n : Nat) :
    let t := Clock.installed r req.cell dest
    advance m (n+3) r q = advance m n t dest ∧
    ∃ cutoff, (cutoff = none ∨ cutoff = some (q.ctrl.ticks+1)) ∧
      threshold p b.depth o m (n+3) r q = both cutoff (threshold p b.depth o m n t dest) := by
  have rewriteRows :
      (((Clock.installed r req.cell v).resume 1 10 z).resume 1 10 dest) =
        Clock.installed r req.cell dest := by
    simp only [Clock.installed,Tasks.Pool.resume,Tasks.Table.put,
      Tasks.Pool.mk.injEq,Tasks.Table.mk.injEq]
    exact ⟨⟨trivial,by funext j; split <;> simp_all⟩,trivial⟩
  dsimp only
  constructor
  · simp only [advance,create,last,send,consume,rewriteRows]
  refine ⟨bound p b.depth o m v,?_,?_⟩
  · unfold bound
    split
    · exact .inl rfl
    · exact .inr (congrArg some (last ▸ issueAt made r.cells.next))
  simp only [threshold,create,last,send,consume,rewriteRows,created made,unasked noneAt,both]

#print axioms unasked
#print axioms notWrapped
#print axioms created
#print axioms issueAt
#print axioms three
end Answers
end Startup.Offset
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
