import HostCellFiniteDetachCut

/-! Run setup, the granted fork, handoff, detach, listener close and
    polling on a single dispatcher. The service continuation remains
    a parameter. Neither polling nor the cut consumes a worker action. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Detach
open Schema Raw.Full HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 5900000
set_option maxRecDepth 8192

open Raw.Full.Goal

def act (p : Schema.Program) (f : Func) (worker : Start → Act) (x : Start) : Act :=
  if x.ctrl.live.fid == 7 then worker x
  else if x.ctrl.live.fid == 10 then
    if place Raw.machine x.ctrl.live.stack == 55 then action p f x
    else if place Raw.machine x.ctrl.live.stack == 69 then finish p f x
    else Finite.act p x
  else Finite.act p x

def machine (p : Schema.Program) (f : Func) (worker : Start → Act) :=
  Finite.machine p (act p f worker)

def gates (p : Schema.Program) (s : Chain) (z : Start) : Bool :=
  place Raw.machine (s.success grant).ctrl.live.stack == 25 &&
    (s.success grant).ctrl.live.fid == 10 && pending p (back z childId)

def result (pool : Table) (p : Schema.Program) (g : Start) (x : Int) :=
  EchoCounter.after pool 1 10 2 3 .poll (save p g) x

variable {p : Schema.Program} {f decl : Func} {z child t r g a u w : Start} {x : Int}
    {s : Chain} {worker : Start → Act} {body : EchoStart.Body} {pool : Table}

private theorem same {v : Start} (h : act p f worker v = Finite.act p v) :
    (machine p f worker).dispatch v = (Finite.host p).dispatch v := by
  simp only [machine,Finite.host,Finite.machine,h]

theorem ready (spawn : Spawned p s z child) (sites : gates p s z = true) :
    (machine p f worker).dispatch (s.success grant) = .spawn 14 child (back z) := by
  simp only [gates,Bool.and_eq_true,beq_iff_eq] at sites
  apply Eq.trans _ spawn.launch
  apply same
  simp only [act,sites.1.1,sites.1.2]
  rfl

theorem handoff (d : Child.Dispatch p decl body z budget cells 1 1 child w)
    (ok : Child.enter p budget child = some w) :
    (machine p f worker).dispatch child = .next w := by
  apply Eq.trans _ (transfer d ok)
  apply same
  obtain ⟨_,_,_,_,_,_,atStart,_⟩ := d.controls
  have id : child.ctrl.live.fid = 14 := by rw [atStart]; rfl
  simp only [act,id]
  rfl

theorem forward (d : Child.Dispatch p decl body z budget cells 1 1 child w) :
    (machine p f worker).dispatch w = worker w := by
  obtain ⟨_,_,_,_,_,_,_,entry,_⟩ := d.controls
  have name : w.ctrl.live.fid = 7 := by rw [entry]; rfl
  have miss : advance p budget w (.take 12 8 24 7) = none := by
    simp [advance,name,guard]
  have no : Mutex.make p budget w = none := by simp [Mutex.make,miss]
  simp [machine,Finite.machine,d.held.2,Child.rights,Mutex.dispatch,no,Mutex.wrap,
    act,name]

theorem poll (spawn : Spawned p s z child) (sites : gates p s z = true)
    (cert : Pending p f z t r g) :
    (machine p f worker).dispatch (back z childId) = .atomic 2 3 (EchoCounter.op .poll (save p g)) := by
  obtain ⟨_,_,_,_,_,_,init,_⟩ := spawn.actual
  have due := (Bool.and_eq_true_iff.mp sites).2
  simp only [pending,Bool.and_eq_true,Option.isNone_iff_eq_none,beq_iff_eq] at due
  have pos : place Raw.machine (back z childId).ctrl.live.stack = 55 := init.atResult
  have frame : (back z childId).aux = setSlot fixed 35 (some (HostSpawn.answer childId)) := by
    simp only [back,init.same,init.frame]
  have route : act p f worker (back z childId) = action p f (back z childId) := by
    simp only [act,due.2,pos]
    rfl
  rw [← cert.issued]
  simp only [machine,Finite.machine,frame,due.1,route]
  rfl

theorem pollStep (issue : (machine p f worker).dispatch (back z childId) =
      .atomic 2 3 (EchoCounter.op .poll (save p g)))
    (parent : pool.tasks.read 1 = some (.live 10 (back z childId)))
    (old : pool.cells.read 2 = some ⟨.atomic,3,EchoCounter.word x⟩) :
    let v := result pool p g x
    Tasks.Step (machine p f worker) (.running pool) (.running v) ∧
      v.tasks.read 1 = some (.live 10 (resume p g x)) ∧ v.tasks.read 2 = pool.tasks.read 2 ∧
      v.cells.read 2 = some ⟨.atomic,3,EchoCounter.word x⟩ ∧ v.cells.read 1 = pool.cells.read 1 ∧
      ∀ out, Choices.Chosen (machine p f worker) pool 1 out ↔ out = .running v := by
  intro v
  have exactStep (out : Choices.State) :
      Choices.Chosen (machine p f worker) pool 1 out ↔ out = .running v := by
    constructor
    · rintro ⟨_,_,slot,fire⟩
      rw [parent] at slot
      cases slot
      rw [issue] at fire
      exact (EchoCounter.transition rfl old).mp fire
    · rintro rfl
      refine ⟨_,_,parent,?_⟩
      rw [issue]
      exact (EchoCounter.transition rfl old).mpr rfl
  obtain ⟨_,_,slot,fire⟩ := (exactStep _).mpr rfl
  exact ⟨.schedule slot fire,EchoCounter.continued,rfl,EchoCounter.contents,
    EchoCounter.other (by decide),exactStep⟩

theorem limited (cert : Pending p f z t r g) (cut : Cutoff p f g x a u) :
    (machine p f worker).dispatch (resume p g x) = .fault .limit := by
  have due := cut.due
  simp only [pending,Bool.and_eq_true,Option.isNone_iff_eq_none,beq_iff_eq] at due
  have frame : (resume p g x).aux = fixed := cert.frame
  have route : act p f worker (resume p g x) = finish p f (resume p g x) := by
    simp only [act,due.2,cut.atCompare]
    rfl
  rw [← cut.limit]
  simp only [machine,Finite.machine,frame,due.1,route]
  rfl

#print axioms ready
#print axioms handoff
#print axioms forward
#print axioms poll
#print axioms pollStep
#print axioms limited
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Detach
