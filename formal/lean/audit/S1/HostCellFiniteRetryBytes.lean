import HostCellFiniteRetryRun
import HostCellFiniteParkRetire

/-! Recover both early polls and wake orders from the same program
    bytes as the returning control trace. Delivery and registry
    reclamation are projections of the checked schedule. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Park.Recheck
open Schema Raw.Full Raw.Full.Goal SharedCells HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def check (bs : List UInt8) :
    Option (Schema.Program × Func × Chain × Start × Start × Start × Start × Start × Start × Ending.Ctrl) := do
  let (p,f,s,z,child,g) ← Detach.check bs
  guard (EchoHandoff.verify p && EchoClose.accepts p && (WorkerTurn.first z).status == -1)
  let (a,u) ← Detach.cut p f g 0
  guard (Detach.tailSites a == [0] && Park.declaration p && hole u 48)
  let (v,q) ← retry p f u
  guard (Ending.returned p q)
  let last ← Ending.releaseAt limit p f q
  return (p,f,s,z,child,g,u,v,q,last)

variable {bs : List UInt8} {p : Schema.Program} {f : Func} {s : Chain}
    {z child g u v q : Start} {last : Ending.Ctrl}

structure Completed (p : Schema.Program) (f : Func) (s : Chain) (z child g u v q : Start)
    (last : Ending.Ctrl) : Prop where
  parent : Detach.Checked p f s z child g
  poll : ∃ a, Detach.Cutoff p f g 0 a u
  parkSite : Park.park p limit u = some (Raw.step Raw.machine p limit {switches := true} u.ctrl).state
  resumed : (Park.resume p limit u).ctrl.ticks = 129 ∧
    (store (Park.resume p limit u)).locals[48]? = some (number 0 .I64)
  compared : Repeated p f u v q
  exit : Ending.EndedAt limit p f q last
  played : ∃ c xs, Ending.ExecutionAt 138 178 p c xs last
  cleanup : ∀ name : Nat → Nat, name 1 ≠ name 2 →
    ∃ w r, Park.Worker p f s g w r ∧
      Tasks.Reachable (full p f) (.running s.firstPool) (.running (Park.finished r)) ∧
      (∀ now cancel timeout, Park.Delivery p limit u w now cancel timeout) ∧
      (∀ out, Tasks.Fire (full p f) (Park.finished r) 1 10
        (.atomic 2 3 (EchoCounter.op .poll (save p v))) out ↔ out = .running (polledAgain p r v)) ∧
      (polledAgain p r v).tasks.read 1 = some (.live 10 (loaded p v)) ∧
      (polledAgain p r v).tasks.read 2 = some (.done 14 Raw.Full.unit) ∧
      Again.Count (polledAgain p r v) 1 ∧
      Retire.Cleared p name (Park.finished r) (Detach.resume p g 0) ∧
      ∀ i, (Retire.residual (Park.finished r)).read i = none

theorem fromBytes (ok : check bs = some (p,f,s,z,child,g,u,v,q,last)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ Completed p f s z child g u v q last := by
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq,Prod.exists] at ok
  obtain ⟨p,f,s,z,child,g,read,_,guarded,a,u,path,_,tag,v,q,ran,_,value,_,result,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := ok
  have job : serviceCheck bs = some (p,s,z,child) := by
    simp only [Detach.check,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.exists,Prod.mk.injEq] at read
    obtain ⟨p,s,z,child,start,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,
      rfl,rfl,rfl,rfl,rfl,rfl⟩ := read
    simp only [serviceCheck,start,Option.bind_eq_bind,Option.bind_some,guarded,guard,if_true,pure]
  obtain ⟨unique,cert⟩ := Detach.fromBytes read
  obtain ⟨_,_,_,_,pending,_⟩ := cert.steps
  have atTest := Detach.cutoff pending path
  simp only [Bool.and_eq_true,beq_iff_eq] at tag
  obtain ⟨⟨tail,decl⟩,free⟩ := tag
  have done := Ending.ended result value
  have second := repeated atTest pending.frame free ran
  have room : 129 ≤ limit.steps := by decide
  refine ⟨unique,cert,⟨a,atTest⟩,(Park.switched atTest decl free room).2.2,
    ⟨(Park.switched atTest decl free room).2.1,(Park.installed free p limit).2.1⟩,
    second,done,execution cert atTest tail decl free second done,?_⟩
  intro name ne
  obtain ⟨_,w,r,worker,reach,delivery,_,_,clear⟩ :=
    Park.retireFromBytes read job atTest decl free room ne
  obtain ⟨fire,active,ret,count⟩ := readOne worker v
  exact ⟨w,r,worker,reach,delivery,fire,active,ret,count,clear,clear.erased.empty⟩

#print axioms fromBytes
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Park.Recheck
