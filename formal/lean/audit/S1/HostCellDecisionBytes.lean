import HostCellDecisionBound

/-! A finite terminal classification for the exact Echo setup and
    first reply. Check the tape read in the inspected spawn state.
    Quantify over all allocation answers and scheduler choices. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Decision
open Schema Raw.Full HostReserve.VC.Package.Echo.Parent
open Choices
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def inspect (bytes : List UInt8) : Option (Schema.Program × Chain) := do
  let p ← EchoLock.decode bytes
  let (s,_,_,z,_) ← Accept.inspect p
  let _ ← EchoParent.Launch.inspect p
  let _ ← Post.validate p z (Post.selected false)
  let _ ← Post.validate p z (Post.selected true)
  guard (Goal.EchoHandoff.verify p && EchoClose.accepts p && decide ((WorkerTurn.first z).status ≤ 0))
  return (p,s)

variable {p : Schema.Program} {s : Chain} {launch z child : Start}
  {decl : Func} {deny accept : Post.Config} {bytes : List UInt8}

theorem inspectSound (ok : inspect bytes = some (p,s)) :
    (∀ q, Raw.Represents bytes q ↔ q = p) ∧
    ∃ launch z child decl deny accept, Checked p s launch z child decl deny accept ∧
      (WorkerTurn.first z).status ≤ 0 := by
  simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Bool.and_eq_true,decide_eq_true_eq,Option.pure_def,Option.some.injEq,Prod.mk.injEq,Prod.exists] at ok
  obtain ⟨p,read,s,header,launch,z,child,input,f,out,fn,deny,v,no,accept,u,yes,_,
    ⟨⟨handoff,close⟩,status⟩,rfl,rfl⟩ := ok
  have actual : EchoClose.verify bytes = true := (Option.any_eq_true ..).mpr ⟨p,read,close⟩
  obtain ⟨q,g,loc,code,a,decoded,unique,bundle⟩ := EchoClose.checked actual
  rw [EchoLock.decodeExact,decoded] at read
  cases read
  exact ⟨unique,launch,z,child,g,deny,accept,⟨⟨_,input⟩,⟨_,_,fn⟩,⟨_,no⟩,⟨_,yes⟩,handoff,
    ⟨_,_,_,bundle⟩,close⟩,status⟩

def verdict (o : Heap.Oracle) : Choices.State :=
  if o 0 && o 1 then .fault .limit else .exit (number 2 .U8)

theorem existsPath [Goal.Meaning] (h : Checked p s launch z child decl deny accept) (o : Heap.Oracle) :
    Tasks.Reachable (host p o) (.running s.firstPool) (verdict o) := by
  obtain ⟨header,input⟩ := h.inspect
  have before := prelude input o (WorkerTurn.handle p)
  unfold verdict
  split
  · rename_i ok
    obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨_,_,fn⟩ := h.launchFn
    obtain ⟨_,ok⟩ := h.granted
    have reached := regression (service := WorkerTurn.handle p) (yes := true)
      (Accept.scheduled input fn one two) ok
    exact .step reached.2.2.1 reached.2.2.2.1
  · rename_i no
    rw [if_neg no] at before
    exact before.reached

theorem complete (ok : inspect bytes = some (p,s)) :
    (∀ q, Raw.Represents bytes q ↔ q = p) ∧ ∀ (o : Heap.Oracle) (out : Choices.State),
      Tasks.Reachable (host p o) (.running s.firstPool) out ∧ Stopped (host p o) out ↔
        out = verdict o := by
  letI : Goal.Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
  obtain ⟨unique,_,_,_,_,_,_,checked,reply⟩ := inspectSound ok
  refine ⟨unique,fun o out => ⟨fun h => terminals checked reply h.1 h.2,?_⟩⟩
  rintro rfl
  refine ⟨existsPath checked o,?_⟩
  unfold verdict
  split <;> intro _ step <;> cases step

theorem boundedFromBytes (ok : inspect bytes = some (p,s)) (o : Heap.Oracle) :
    (∀ q, Raw.Represents bytes q ↔ q = p) ∧
    (∀ out, Tasks.Reachable (host p o) (.running s.firstPool) out →
      Tasks.Reachable (host p o) out (verdict o) ∧ (Stopped (host p o) out ↔ out = verdict o)) ∧
    (∀ (path : Nat → Choices.State) ids n, path 0 = .running s.firstPool → Run (host p o) path ids n →
      n ≤ if o 0 && o 1 then 13 else if o 0 then 6 else 3) ∧
    ∀ path : Nat → Choices.State, path 0 = .running s.firstPool →
      ¬ ∀ j, Tasks.Step (host p o) (path j) (path (j+1)) := by
  letI : Goal.Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
  obtain ⟨unique,_,_,_,_,_,_,checked,reply⟩ := inspectSound ok
  refine ⟨unique,?_,fun _ _ _ beg run => bounded checked reply beg run,fun _ beg => finite checked reply beg⟩
  intro out reach
  have iff := (complete ok).2 o out
  exact ⟨completes checked reply reach,fun stop => iff.mp ⟨reach,stop⟩,fun h => (iff.mpr h).2⟩

#print axioms boundedFromBytes
#print axioms inspectSound
#print axioms existsPath
#print axioms complete
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Decision
