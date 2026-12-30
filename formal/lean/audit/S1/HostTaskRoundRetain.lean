import HostTaskRoundMixed

/-! An issued slot never gets reused. Unselected workers keep
    their whole row. Once a result is recorded, every later prefix
    retains that value and excludes the worker from selection. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open Tasks.Selection (fork readCell readCell_iff)
open Cycle (Stamp)
variable {m : Mutex.Machine} {r t u : Mutex.Table} {yes charge : Bool}
    {q w : Mutex.Start} {s : Stamp} {misses : Nat}

variable {a : HostBox.Request emptyObs} {ds : History} {es xs ys : List Event}
    {x : Raw.Full.Value}

theorem Issued.previous (head : Issued m r t (ending ⟨0,0,0⟩ ds) yes misses)
    (inv : Inventory r ds) (low : 2 ≤ i) (hi : i < 2 + grants ds) :
    t.tasks.read i = r.tasks.read i ∧ i < 2 + grants (ds ++ [(yes,misses)]) := by
  have cur := inv.cursor
  refine ⟨head.kept i (by omega) (by omega),?_⟩
  rw [lastGrant]
  split <;> omega

theorem Mixed.unselected (path : Mixed m r ds es t) (inv : Inventory r ds)
    (low : 2 ≤ i) (hi : i < 2 + grants ds) (skip : Event.worker i ∉ es) :
    t.tasks.read i = r.tasks.read i := by
  induction path with
  | stop => rfl
  | parent head _ ih =>
    obtain ⟨atStart,lt⟩ := head.previous inv low hi
    exact (ih (head.extended inv) lt (fun h => skip (.tail _ h))).trans atStart
  | @worker _ _ _ _ j _ head _ ih =>
    have ne : i ≠ j := by rintro rfl; exact skip (.head _)
    exact (ih (head.preserves inv) hi (fun h => skip (.tail _ h))).trans (head.kept i ne)

theorem Mixed.retains (path : Mixed m r ds es t) (inv : Inventory r ds)
    (low : 2 ≤ i) (done : r.tasks.read i = some (.done 14 x)) :
    t.tasks.read i = some (.done 14 x) ∧ Event.worker i ∉ es := by
  induction path with
  | stop => exact ⟨done,List.not_mem_nil⟩
  | parent head _ ih =>
    have hi := (inv.rows i low).mp (.inr ⟨x,done⟩)
    obtain ⟨kept,absent⟩ := ih (head.extended inv) ((head.previous inv low hi).1.trans done)
    exact ⟨kept,by simpa using absent⟩
  | @worker _ _ _ _ j _ head _ ih =>
    have ne : i ≠ j := by
      rintro rfl
      obtain ⟨_,_,⟨_,live⟩,_⟩ := head.selected inv
      rw [done] at live
      cases live
    obtain ⟨kept,absent⟩ := ih (head.preserves inv) ((head.kept i ne).trans done)
    exact ⟨kept,by simp [ne,absent]⟩

theorem retainedResult (ok : interleave bs a (xs ++ ys) = some (p,t))
    (cut : interleave bs a xs = some (p,r)) (low : 2 ≤ i)
    (done : r.tasks.read i = some (.done 14 x)) :
    t.tasks.read i = some (.done 14 x) ∧ Event.worker i ∉ ys := by
  obtain ⟨mid,_,inv,path,unique⟩ := interleave_cut ok
  obtain rfl := unique r cut
  exact path.retains inv low done


#print axioms Issued.previous
#print axioms Mixed.unselected
#print axioms Mixed.retains
#print axioms retainedResult
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
