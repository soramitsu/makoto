import HostCellFiniteBound

/-! Couple both checks on the same bytes, child and parent. Reading
    the counter after the increment is attainable on a real schedule.
    Reading earlier cannot see that increment. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite
open Schema Raw.Full Raw.Full.Goal SharedCells HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

open Again (Count mark PairRun)
open Choices (Chosen)

def Observation (p : Schema.Program) (f : Func) (z g : Start) (initial : Table)
    (n : Nat) : Prop :=
  let m := full p f
  ∃ r, Tasks.Reachable m (.running initial) (.running r) ∧ Waiting p f z g r n ∧
    let v := polled p g r n
    let q := Detach.resume p g (mark n)
    Tasks.Reachable m (.running initial) (.running v) ∧
    (∀ out, Chosen m r 1 out ↔ out = .running v) ∧
    v.tasks.read 1 = some (.live 10 q) ∧
    (store q).locals[46]? = some (EchoCounter.word (mark n)) ∧
    (store q).locals[22]? = some (EchoCounter.word 1) ∧
    (∃ a u, Detach.Cutoff p f g (mark n) a u) ∧
    PairRun m v v false n 0 ∧ Tasks.Reachable m (.running v) (.fault .limit)

variable {bs : List UInt8} {p : Schema.Program} {f : Func} {s : Chain} {z child g : Start}

theorem allFromBytes (parent : Detach.check bs = some (p,f,s,z,child,g))
    (job : serviceCheck bs = some (p,s,z,child)) :
    let m := full p f
    let v := Detach.granted s z child
    (∀ q, Raw.Represents bs q ↔ q = p) ∧
    Tasks.Reachable m (.running s.firstPool) (.running v) ∧
    Waiting p f z g v 0 ∧
    (∀ n, n ≤ 3 → Observation p f z g v n) ∧
    (∀ path ids n, path 0 = .running v → Decision.Run m path ids n → n ≤ 5) ∧
    ∀ out, Tasks.Reachable m (.running v) out → Decision.Stopped m out → out = .fault .limit := by
  intro m v
  obtain ⟨unique,cert⟩ := Detach.fromBytes parent
  obtain ⟨_,_,w,decl,b,t,served⟩ := serviceFromBytes job
  obtain ⟨start,ready⟩ := waiting cert served.initial
  refine ⟨unique,start,ready,?_,fun _ _ _ beg run => ready.bound run beg,
    fun _ => ready.terminal⟩
  intro n le
  obtain ⟨u,reach,h⟩ := ready.orders n le
  obtain ⟨act,loaded,same⟩ := h.poll
  obtain ⟨_,_,_,_,pending,_⟩ := cert.steps
  obtain ⟨_,word,accepted,_⟩ := pending.installed (mark n)
  have range : mark n = 0 ∨ mark n = 1 := by unfold mark; split <;> simp
  obtain ⟨_,_,read,fire⟩ := (act _).mpr rfl
  obtain ⟨_,_,current,limit⟩ := same.progress
  exact ⟨u,reach,h,.step reach (.schedule read fire),act,loaded,word,accepted,cert.both _ range,
    same,.step .refl (.schedule current limit)⟩

#print axioms allFromBytes
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite
