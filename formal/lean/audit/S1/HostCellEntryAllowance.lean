import HostCellEntryListener
import HostHeapStepBudget

/-! At fixed call depth, changing the step allowance cannot affect a
    path ending strictly before both limits. Use the same constructor
    read at its end, including the complete ordinary state. -/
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

theorem sameEvent (before : c.ticks < b.steps) (after : c.ticks < u.steps)
    (depth : u.depth = b.depth) (advice : Raw.Advice) :
    Raw.step Raw.machine p u advice c = Raw.step Raw.machine p b advice c := by
  rcases Nat.le_total u.steps b.steps with le|le
  · exact StepBudget.same le depth (by unfold spent;split <;> simp [after])
  · exact (StepBudget.same le depth.symm (by unfold spent;split <;> simp [before])).symm

theorem beforeEnd (path : Live Raw.machine (engine obs o) p f b n c s z v) :
    c.ticks ≤ z.ticks := by
  induction path with
  | here => exact Nat.le_refl _
  | more _ _ ih => exact Nat.le_trans (Sequence.later _) ih

theorem samePrefix (path : Live Raw.machine (engine obs o) p f b n c s z v)
    (before : z.ticks < b.steps) (after : z.ticks < u.steps) (depth : u.depth = b.depth) :
    Live Raw.machine (engine obs o) p f u n c s z v := by
  induction path with
  | here => exact .here _ _
  | @more j c z s v d go tail ih =>
    have early := Nat.le_trans (Sequence.later _) (beforeEnd tail)
    have same := sameEvent (p := p) (Nat.lt_of_le_of_lt early before) (Nat.lt_of_le_of_lt early after)
      depth d.advice
    obtain ⟨effect,shape,status,result⟩ := go
    apply Live.more (d := d) ⟨effect,shape,by rw [same]; exact status,result⟩
    rw [same]
    exact ih before after

theorem sameHit (h : Hit p f b o q) (room : q.ctrl.ticks < u.steps)
    (depth : u.depth = b.depth) : Hit p f u o q := by
  have same (j : Constructor.Site) : caller p u q j = caller p b q j := by
    simp only [caller,room,h.time,depth]
  have identical : make p u q = make p b q := by simp only [make,same]
  exact ⟨room,h.stopped,by rw [identical]; exact h.made,h.blank⟩

theorem outOfTime (h : Hit p f b o q) (late : u.steps ≤ q.ctrl.ticks) :
    spent Raw.machine u q.ctrl = true := by
  obtain ⟨req,made⟩ := h.made
  obtain ⟨_,_,site,_⟩ := (Constructor.prepared made).source
  obtain ⟨_,_,_,_,stack,read⟩ := site.reads
  simp [spent,stack,read,late]

#print axioms samePrefix
#print axioms sameHit
#print axioms outOfTime

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
