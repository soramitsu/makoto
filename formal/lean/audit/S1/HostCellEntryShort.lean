import HostCellEntryAllowance

/-! A short evaluator run or a short program clock is an ordinary
    resource limit. No earlier instruction can instead become the
    synchronization boundary when reducing either allowance. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {obs : Machine.Obs} {b : Raw.Budget}
    {a : HostBox.Request obs} {o : Heap.Oracle} {q : Node obs} {n k : Nat}
    {c : Raw.Config Raw.Window} {s : HostBox.Memory obs} {bs : List UInt8} {t : Store}

variable {u : Raw.Budget} {z : Raw.Config Raw.Window} {v : HostBox.Memory obs}
    {m : Nat}

theorem shortClock (path : Live Raw.machine (engine obs o) p f b k c s z v)
    (before : z.ticks < b.steps) (depth : u.depth = b.depth)
    (short : n ≤ k ∨ spent Raw.machine u z = true) :
    ∃ j ticks, drive Raw.machine (engine obs o) p f u n c s = .rejected .limit j ticks := by
  induction path generalizing n with
  | here =>
    cases n with
    | zero => exact ⟨_,_,rfl⟩
    | succ n =>
      have hit := short.resolve_left (by omega)
      rw [drive,if_pos hit]
      exact ⟨_,_,rfl⟩
  | @more j c z s v d go tail ih =>
    cases n with
    | zero => exact ⟨_,_,rfl⟩
    | succ n =>
      obtain ⟨effect,shape,status,result⟩ := go
      rw [drive]
      cases room : spent Raw.machine u c with
      | true => simp only [ite_true]; exact ⟨_,_,rfl⟩
      | false =>
        have same : Raw.step Raw.machine p u d.advice c = Raw.step Raw.machine p b d.advice c := by
          rcases Nat.le_total u.steps b.steps with le|le
          · exact StepBudget.same le depth room
          · have early := Nat.lt_of_le_of_lt (Nat.le_trans (Sequence.later _) (beforeEnd tail)) before
            exact sameEvent early (Nat.lt_of_lt_of_le early le) depth _
        obtain ⟨site,ticks,h⟩ := ih before (n := n) (short.imp_left Nat.le_of_succ_le_succ)
        refine ⟨site,ticks,?_⟩
        simp only [Bool.false_eq_true,ite_false,effect,shape,ite_true,same,status,result,h]
        rfl

theorem cannotSwitch {site ticks : Nat}
    (failed : drive Raw.machine (engine obs o) p f b n c s = .rejected .limit site ticks) :
    seek p f b o n c s = none := by
  cases hit : seek p f b o n c s with
  | none => rfl
  | some q =>
    obtain ⟨last,_,lt,path⟩ := found hit
    rw [(replay last lt path).2.2] at failed
    cases failed

theorem clockWindow (h : Hit p f b o q)
    (path : Live Raw.machine (engine obs o) p f b k c s q.ctrl q.data)
    (depth : u.depth = b.depth) :
    if k < n ∧ q.ctrl.ticks < u.steps then
      seek p f u o n c s = some q
    else Transcript.Cut (seek p f u o n c s) (drive Raw.machine (engine obs o) p f u n c s) := by
  split
  · rename_i room
    exact exactSearch.mpr ⟨sameHit h room.2 depth,k,room.1,samePrefix path h.time room.2 depth⟩
  · rename_i short
    have low : n ≤ k ∨ spent Raw.machine u q.ctrl = true := by
      by_cases enough : k < n
      · exact .inr (outOfTime h (by omega))
      · exact .inl (by omega)
    obtain ⟨j,ticks,err⟩ := shortClock path h.time depth low
    exact ⟨cannotSwitch err,j,ticks,err⟩

#print axioms shortClock
#print axioms cannotSwitch
#print axioms clockWindow

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
