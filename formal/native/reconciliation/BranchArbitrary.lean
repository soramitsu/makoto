import BranchPrefixes

/-! Recover an unguarded operand-machine execution from any flat input,
up to the first uncovered, unsuccessful or out-of-range instruction.
The cutoff inspects the current bytes on each step, including after a
store. No retail layout or projected trajectory is an assumption. -/
namespace NiuePay.BranchArbitrary
open Trajectory
open Trajectory.Dispatch (Origin)
open RetailDecode (Effect)
open BranchHelper
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000

def bounded (s : Flat.State) : Option Effect := do
  let e ← Prefix.independent s
  if e.next < 2^64 then some e else none

theorem enabled {s : Flat.State} {e : Effect} :
    bounded s = some e ↔ Prefix.independent s = some e ∧ e.next < 2^64 := by
  unfold bounded
  cases val : Prefix.independent s with
  | none => simp
  | some a =>
    simp only [bind,Option.bind_some]
    split <;> simp_all <;> grind

theorem retire {s : Flat.State} {w : Nat} {e : Effect}
    (read : Flat.fetch s.bytes s.pc = some w)
    (site : (s.pc,w) ∈ HiddenRegisters.sites) (ok : bounded s = some e)
    (m : Model) (valid : Valid m) (h : State) (start : h.pc = s.pc) :
    ∃ v : Result, v.state.pc = e.next ∧ ∀ a lse dev,
      BranchOperands.issue m a lse dev s h = some (Flat.commit s e,v.state,v.announced) := by
  obtain ⟨indep,fits⟩ := enabled.mp ok
  have exec := indep
  simp only [Prefix.independent,read,bind,Option.bind_some] at exec
  obtain ⟨q,_,dest,sel⟩ := chosen read site exec fits
  have nextPc : next h.pc q = e.next := by rw [start]; exact dest
  obtain ⟨v,action,addr⟩ := retired m valid h q (nextPc.symm ▸ fits)
  have pc := addr.trans nextPc
  refine ⟨v,pc,?_⟩
  intro a lse dev
  by_cases b : SailControl.isBranch w = true
  · obtain ⟨r,_,_,runs⟩ := BranchOperands.binding site b exec fits
    obtain ⟨es,seen,done,asked,found⟩ := runs a
    have eq : r = q := Option.some.inj (found.symm.trans (sel a))
    subst r
    simp only [BranchOperands.issue,read,b,if_true,seen,done,asked,action,pc,bind,
      Option.bind_some,Option.pure_def]
    rfl
  · have fired : Condition.effect a s = some e := (Prefix.localEq a s w read site).trans indep
    obtain ⟨_,_,_,live⟩ := MemoryCalls.localStep a lse dev read site fired
    simp only [BranchOperands.issue,read,b,BranchHelper.issue,live,sel,action,pc,bind,
      Option.bind_some,Option.pure_def]
    rfl

def Reached (m : Model) (s : Flat.State) (h : State) (r : Prefix.Result) : Prop :=
  ∃ v events, State.pc v = r.state.pc ∧ List.length events = r.trace.length ∧
    ∀ a lse dev, BranchOperands.drive m a lse dev r.trace.length s h =
      some (r.state,v,events)

theorem advance (m : Model) (valid : Valid m) (n : Nat) (s : Flat.State)
    (h : State) (start : h.pc = s.pc) :
    Reached m s h (Prefix.run bounded n s) := by
  induction n generalizing s h with
  | zero => exact ⟨h,[],start,rfl,fun _ _ _ => rfl⟩
  | succ n ih =>
    rw [Prefix.run]
    split
    · exact ⟨h,[],start,rfl,fun _ _ _ => rfl⟩
    · rename_i w read
      split
      · rename_i site
        split
        · exact ⟨h,[],start,rfl,fun _ _ _ => rfl⟩
        · rename_i e ok
          obtain ⟨v,pc,stepEq⟩ := retire read site ok m valid h start
          obtain ⟨u,events,addr,len,tail⟩ := ih (Flat.commit s e) v.state pc
          refine ⟨u,v.announced::events,addr,congrArg Nat.succ len,?_⟩
          intro a lse dev
          simp only [BranchOperands.drive,stepEq,bind,Option.bind_some,
            tail,Option.pure_def]
      · exact ⟨h,[],start,rfl,fun _ _ _ => rfl⟩

theorem paired {a b : Model} (valid : Valid a) (matched : a = b)
    (n : Nat) (s : Flat.State) (h : State) (start : h.pc = s.pc) :
    let r := Prefix.run bounded n s
    Prefix.Boundary bounded n r ∧
      ∃ v events, State.pc v = r.state.pc ∧ List.length events = r.trace.length ∧
        ∀ lse dev,
          BranchOperands.drive a .sail lse dev r.trace.length s h = some (r.state,v,events) ∧
          BranchOperands.drive b .generated lse dev r.trace.length s h = some (r.state,v,events) := by
  subst b
  obtain ⟨u,es,pc,len,seen⟩ := advance a valid n s h start
  exact ⟨Prefix.boundary _ _ _,u,es,pc,len,fun lse dev =>
    ⟨seen .sail lse dev,seen .generated lse dev⟩⟩

#print axioms enabled
#print axioms retire
#print axioms advance
#print axioms paired
end NiuePay.BranchArbitrary
