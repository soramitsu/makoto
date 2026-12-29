import HostCellFiniteDetachRun

/-! A nonempty path on one schedule, scoped to a granted worker.
    Keep both outcomes of the first comparison tied to the original
    code and budget. Only a scheduler fire can supply the load. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Detach
open Schema Raw.Full HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 5900000
set_option maxRecDepth 8192

open Raw.Full.Goal

def check (bs : List UInt8) :
    Option (Schema.Program × Func × Chain × Start × Start × Start) := do
  let (p,s,z,child) ← Finite.check bs
  let f ← p.fns[10]?
  guard (gates p s z)
  let (_,t) ← turn p (back z childId)
  let (r,g) ← shutdown p f t
  guard (status r == -1)
  let _ ← cut p f g 0
  let _ ← cut p f g 1
  return (p,f,s,z,child,g)

structure Checked (p : Schema.Program) (f : Func) (s : Chain) (z child g : Start) : Prop where
  spawn : Spawned p s z child
  sites : gates p s z = true
  steps : ∃ stop t r, Spent p z stop t ∧ Pending p f z t r g ∧ status r = -1
  both : ∀ x : Int, x = 0 ∨ x = 1 → ∃ a u, Cutoff p f g x a u

variable {p : Schema.Program} {f : Func} {s : Chain} {z child g : Start} {bs : List UInt8}

theorem fromBytes (ok : check bs = some (p,f,s,z,child,g)) :
    (∀ v, Raw.Represents bs v ↔ v = p) ∧ Checked p f s z child g := by
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,beq_iff_eq,
    Option.pure_def,Option.some.injEq,Prod.exists,Prod.mk.injEq] at ok
  obtain ⟨p,s,z,child,start,f,fn,_,sites,stop,t,took,r,g,closed,_,status,
    a,u,first,b,v,second,rfl,rfl,rfl,rfl,rfl,rfl⟩ := ok
  obtain ⟨unique,spawn⟩ := spawnedFromBytes start
  obtain ⟨_,_,_,_,_,_,init,_⟩ := spawn.actual
  cases Option.some.inj (init.entry.fn.symm.trans fn)
  have cert := prepared init took closed
  refine ⟨unique,spawn,sites,⟨_,_,_,detached init took,cert,status⟩,?_⟩
  rintro x (rfl | rfl)
  · exact ⟨a,u,cutoff cert first⟩
  · exact ⟨b,v,cutoff cert second⟩

def granted (s : Chain) (z child : Start) := resultPool (s.finished grant) z child true

theorem Checked.schedule (cert : Checked p f s z child g) (worker : Start → Act) :
    let m := machine p f worker
    let v := granted s z child
    Tasks.Reachable m (.running s.firstPool) (.running v) ∧
      m.dispatch (back z childId) = .atomic 2 3 (EchoCounter.op .poll (save p g)) ∧
      ∃ decl body sp w, EchoStart.Worker p decl body sp ∧
        Child.Dispatch p decl body z budget cells 1 1 child w ∧
        m.dispatch w = worker w ∧
        Tasks.Step m (.running v) (.running (v.resume 2 14 w)) ∧
        (v.resume 2 14 w).tasks.read 1 = some (.live 10 (back z childId)) ∧
        (v.resume 2 14 w).tasks.read 2 = some (.live 14 w) ∧
        (v.resume 2 14 w).cells.read 2 = some ⟨.atomic,3,EchoCounter.word 0⟩ := by
  intro m v
  obtain ⟨_,_,_,_,pending,_⟩ := cert.steps
  have setup := cert.spawn.setup
  have reached : Tasks.Reachable m (.running s.firstPool) (.running v) := by
    refine .step (setup.reached (act p f worker)) (.schedule setup.resident.1 ?_)
    rw [ready cert.spawn cert.sites]
    exact .spawnYes
  obtain ⟨decl,body,sp,w,entry,d,ok,_⟩ := cert.spawn.service
  refine ⟨reached,poll cert.spawn cert.sites pending,decl,body,sp,w,entry,d,forward d,?_,
    rfl,rfl,setup.resident.2.2.1⟩
  have live : v.tasks.read 2 = some (.live 14 child) := rfl
  refine .schedule live ?_
  rw [handoff d ok]
  exact .next

theorem Checked.zero (cert : Checked p f s z child g) (worker : Start → Act) :
    let m := machine p f worker
    let v := granted s z child
    let u := result v p g 0
    Tasks.Reachable m (.running s.firstPool) (.running u) ∧
      u.tasks.read 1 = some (.live 10 (resume p g 0)) ∧
      u.tasks.read 2 = some (.live 14 child) ∧
      u.cells.read 2 = some ⟨.atomic,3,EchoCounter.word 0⟩ ∧
      (store (resume p g 0)).locals[46]? = some (EchoCounter.word 0) ∧
      Tasks.Step m (.running u) (.fault .limit) ∧
      Tasks.Reachable m (.running s.firstPool) (.fault .limit) := by
  intro m v u
  obtain ⟨reached,issued,_⟩ := cert.schedule worker
  have live : v.tasks.read 1 = some (.live 10 (back z childId)) := rfl
  have old : v.cells.read 2 = some ⟨.atomic,3,EchoCounter.word 0⟩ := cert.spawn.setup.resident.2.2.1
  obtain ⟨step,parent,_,kept,_⟩ := pollStep issued live old
  obtain ⟨_,_,_,_,pending,_⟩ := cert.steps
  obtain ⟨_,_,cut⟩ := cert.both 0 (.inl rfl)
  have last : Tasks.Step m (.running u) (.fault .limit) := by
    refine .schedule parent ?_
    rw [limited pending cut]
    exact .fault
  exact ⟨.step reached step,parent,rfl,kept,(pending.installed 0).2.1,last,
    .step (.step reached step) last⟩

#print axioms fromBytes
#print axioms Checked.schedule
#print axioms Checked.zero
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Detach
