import EchoCloseSteps
import EchoWakeSteps

/-! Project the final worker actions after a successful or failed close.
    The nonzero path resolves the current parent's task id. -/
namespace Makoto.S1.EchoClose
open Schema Raw HostLive Tasks EchoCounter EchoWake
open Full hiding word
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

def handles (m a : SharedCells.Handle) : FixedSlots.Table SharedCells.Handle :=
  fun i => (EchoShared.get (EchoShared.worker m a) i).join

def dropSlot (f : Func) (i : Nat) := FixedSlots.dropping f (.Drop ⟨i,[]⟩)

structure Released (f : Func) (m a : SharedCells.Handle) : Prop where
  ready : FixedSlots.Supports (FixedSlots.roots f) (handles m a)
  atomic : dropSlot f 2 = some 2 ∧ handles m a 2 = some a
  mutex : dropSlot f 1 = some 1 ∧ FixedSlots.update (handles m a) (dropSlot f 2) 1 = some m
  cleared : ∀ i, FixedSlots.update (FixedSlots.update (handles m a) (dropSlot f 2))
    (dropSlot f 1) i = none

theorem released {f : Func} (roots : FixedSlots.roots f = [1,2])
    (m a : SharedCells.Handle) : Released f m a := by
  have ready : FixedSlots.Supports [1,2] (handles m a) := by
    intro i
    by_cases one : i = 1
    · simp [handles,EchoShared.worker,EchoShared.get,one]
    by_cases two : i = 2
    · simp [handles,EchoShared.worker,EchoShared.get,two]
    simp [handles,EchoShared.worker,EchoShared.get,one,two]
  have atomic : dropSlot f 2 = some 2 := by simp [dropSlot,FixedSlots.dropping,roots]
  have mutex : dropSlot f 1 = some 1 := by simp [dropSlot,FixedSlots.dropping,roots]
  refine ⟨by rw [roots]; exact ready,⟨atomic,rfl⟩,⟨mutex,by rw [atomic]; rfl⟩,?_⟩
  intro i
  rw [atomic,mutex]
  have nothing := FixedSlots.removed (FixedSlots.removed ready 2) 1 i
  simp [FixedSlots.erase] at nothing
  exact nothing

variable {p : Schema.Program} {f : Func} {sp : Nat → Span} {s : Store}
    {socket : Int} {obs : Host.Observe Inputs} {r : Host.Reply} {w : Effects.World}
    {d : Context} {a : EchoCounter.Site → Stmt}
    {u : ServicePool} {z : Stage} {i t : Nat}

def taken (sp : Nat → Span) : Raw.Block := [⟨notify,56,sp 56⟩]
def conditional (sp : Nat → Span) : Stmt := ⟨.If (.Copy 37) (taken sp) [],55,sp 55⟩

theorem select (p : Schema.Program) (sp : Nat → Span) (n : Int) :
    Raw.plan p {condition := decide (n ≠ 0)} (conditional sp) =
      .enter (if n = 0 then [] else taken sp) := by
  by_cases eq : n = 0 <;> simp [Raw.plan,conditional,eq]

def signalled (d : Context) (u : ServicePool) (i t : Nat) (x : Int) :=
  (served d u i t x).resume i t .done

structure Projected (d : Context) (u : ServicePool) (z : Stage)
    (i t : Nat) (m : SharedCells.Handle) (sp : Nat → Span) (x : Int) : Prop where
  before : u.cells.read d.id = some ⟨.atomic,d.cell,word x⟩
  fits : Data.inRange .U64 x = true
  atomic : ∃ action, EchoCounter.request (EchoShared.worker m (EchoShared.counter d.id d.cell))
    d.cell ⟨fetch,52,sp 52⟩ (fun _ _ => EchoCounter.Frame.notify) = some action ∧
    Fire d.machine u i t action (.running (served d u i t x))
  afterFetch : (served d u i t x).cells.read d.id =
    some ⟨.atomic,d.cell,word (wrap false 64 (x+1))⟩
  counted : Move d ⟨u,z⟩ ⟨served d u i t x,z⟩
  signalledParent : Move d ⟨served d u i t x,z⟩ ⟨signalled d u i t x,post z⟩
  cooperative : ∀ codes : Cooperative.Codes V,
    Cooperative.unpark codes (statusOf codes z) = statusOf codes (post z)
  exited : Move d ⟨signalled d u i t x,post z⟩ ⟨retire (signalled d u i t x) i t,post z⟩
  ready : Active d ⟨retire (signalled d u i t x) i t,post z⟩
  returned : (retire (signalled d u i t x) i t).tasks.read i = some (.done t Full.unit)

theorem projected (ok : Valid d a) (running : Active d ⟨u,z⟩)
    (worker : u.tasks.read i = some (.live t .serve))
    (m : SharedCells.Handle) (sp : Nat → Span) :
    ∃ x, Projected d u z i t m sp x := by
  have ne : i ≠ mainId := (numbered ok running worker).2
  obtain ⟨_,_,xs,_,_,_,found,_⟩ :=
    EchoCounter.record d.entry d.limit d.cell ok.2.1 ok.2.2 running.1
  let x := EchoCounter.total xs
  have observed : u.cells.read d.id = some ⟨.atomic,d.cell,word x⟩ := found
  have fit : Data.inRange .U64 x = true := (rangeEq _ _).mpr (wrapFits false 64 _)
  have count : Move d ⟨u,z⟩ ⟨served d u i t x,z⟩ := .serve ne worker observed
  have next : (served d u i t x).tasks.read i = some (.live t .notify) :=
    continued (k := fun _ _ => EchoCounter.Frame.notify) (a := .service) (r := u)
      (j := d.id) (cell := d.cell) (x := x)
  have signal : Move d ⟨served d u i t x,z⟩ ⟨signalled d u i t x,post z⟩ := .signal ne next
  have stop : Move d ⟨signalled d u i t x,post z⟩ ⟨retire (signalled d u i t x) i t,post z⟩ :=
    .finish ne (by simp [signalled,Pool.resume,Tasks.Table.put])
  refine ⟨x,observed,fit,?_,?_,count,signal,fun c => (advertised c z d.limit).1,stop,
    preserves (preserves (preserves running count) signal) stop,?_⟩
  · have located := identified (stmt := ⟨fetch,52,sp 52⟩) (a := .service) rfl m d.cell ok.2.1
    exact (issued (m := d.machine) (i := i) (tag := t) (k := fun _ _ => EchoCounter.Frame.notify)
      (out := .running (served d u i t x)) rfl observed located).mpr rfl
  · exact contents (k := fun _ _ => EchoCounter.Frame.notify) (a := .service)
  · simp [retire,Tasks.Table.put]

structure Shutdown (p : Schema.Program) (f : Func) (sp : Nat → Span)
    (s : Store) (w : Effects.World) (obs : Host.Observe Inputs) (r : Host.Reply)
    (d : Context) (u : ServicePool) (z : Stage) (i t : Nat) (m : SharedCells.Handle) : Prop where
  closedWorker : ∃ x, Done p f s w obs r mainId x ∧ Projected d u z i t m sp x
  signal : Raw.plan p {condition := decide ((mainId : Int) ≠ 0)} (conditional sp) =
    .enter [⟨notify,56,sp 56⟩]
  drops : Released f m (EchoShared.counter d.id d.cell)

theorem shutdown (shape : layout p f = true) (roots : FixedSlots.roots f = [1,2])
    (start : Start p f s socket mainId) (valid : ValidReply obs socket r)
    (ok : Valid d a) (running : Active d ⟨u,z⟩) (worker : u.tasks.read i = some (.live t .serve))
    (m : SharedCells.Handle) : Shutdown p f sp s w obs r d u z i t m := by
  obtain ⟨x,proof⟩ := projected ok running worker m sp
  exact ⟨⟨x,steps shape start valid proof.fits,proof⟩,rfl,released roots _ _⟩

#print axioms projected
#print axioms shutdown
end Makoto.S1.EchoClose
