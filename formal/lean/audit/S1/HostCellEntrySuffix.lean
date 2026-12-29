import HostCellEntryStreams

/-! Neither constructor nor either option branch consumes a host
    reply. Change the remaining tape in the real task state and
    commute this operation with each of those instructions. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {obs : Machine.Obs} {b : Raw.Budget}
    {a : HostBox.Request obs} {o : Heap.Oracle} {q : Node obs} {n k : Nat}
    {c : Raw.Config Raw.Window} {s : HostBox.Memory obs} {bs : List UInt8} {t : Store}

namespace Transcript
variable {rs : Machine.Tape obs} {r : Report obs}

open HostReserve.VC.Package.Echo.Parent (emptyObs root inputsAt)
open Mutex.Accept
open Mutex.Accept.Nested.After.Minimum

variable {chain : Mutex.Chain} {x : Report emptyObs} {replies : Race.Tape}
    {m : Mutex.Machine} {tape : Race.Tape}

open Mutex.Accept.Choices (Forced Solo)
variable {w v : Mutex.Start} {d : Request} {wrap : Wrap} {pool : Mutex.Table}
    {kind : Tasks.Kind} {value : Option Raw.Full.Value}

def later (w : Mutex.Start) (tape : Race.Tape) : Mutex.Start :=
  {w with data := {w.data with host := {w.data.host with tape}}}

theorem build (tape : Race.Tape) :
    make p b (later w tape) = make p b w := by rfl

theorem register (tape : Race.Tape) (i : Nat) :
    registered p b (later w tape) d i = later (registered p b w d i) tape := by rfl

theorem wrapAt (tape : Race.Tape) :
    wrapper p b (later w tape) = wrapper p b w := by rfl

theorem respond (tape : Race.Tape) :
    result p b (later w tape) wrap o = later (result p b w wrap o) tape := by rfl

theorem branchPath (tape : Race.Tape) (grant : Bool) :
    unwrapPath p b (later w tape) kind grant = unwrapPath p b w kind grant := by rfl

theorem unwrapLater (ok : unwrap p b w kind = some (v,value)) (tape : Race.Tape) :
    unwrap p b (later w tape) kind = some (later v tape,value) := by
  simp only [unwrap,branchPath,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Prod.exists,Option.pure_def] at ok ⊢
  obtain ⟨_,hole,u,f,got,ok⟩ := ok
  refine ⟨(),hole,u,f,got,?_⟩
  split at ok
  · rename_i yes
    rw [if_pos yes]
    simp only [Option.bind_eq_some_iff,Calls.guarded,Option.some.injEq,Prod.mk.injEq] at ok ⊢
    obtain ⟨_,free,t,moved,a,h,_,typed,c,run,g,x,y,z,rfl,rfl⟩ := ok
    exact ⟨(),free,t,moved,a,h,(),typed,c,run,g,x,y,z,rfl,rfl⟩
  · rename_i no
    rw [if_neg no]
    simp only [Option.bind_eq_some_iff,Calls.guarded] at ok ⊢
    obtain ⟨_,empty,t,moved,c,run,drop⟩ := ok
    refine ⟨(),empty,t,moved,c,run,?_⟩
    cases kind
    · simp only [Option.bind_some,Option.some.injEq,Prod.mk.injEq] at drop
      obtain ⟨rfl,rfl⟩ := drop
      rfl
    · simp only [Option.bind_eq_some_iff,Calls.guarded,Option.some.injEq,Prod.mk.injEq] at drop ⊢
      obtain ⟨_,free,a,held,_,localOk,out,clear,rfl,rfl⟩ := drop
      exact ⟨(),free,a,held,(),localOk,out,clear,rfl,rfl⟩

#print axioms build
#print axioms register
#print axioms wrapAt
#print axioms respond
#print axioms branchPath
#print axioms unwrapLater
end Transcript
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
