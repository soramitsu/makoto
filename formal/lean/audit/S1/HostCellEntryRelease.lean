import HostCellEntryService

/-! The ordinary entry, decoded constructors, actual setup choices
    and service scheduler operate on one execution. The cutoff is a
    resource limit on two grants, never a successful source return. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {obs : Machine.Obs} {b : Raw.Budget}
    {a : HostBox.Request obs} {o : Heap.Oracle} {q : Node obs} {n k : Nat}
    {c : Raw.Config Raw.Window} {s : HostBox.Memory obs} {bs : List UInt8} {t : Store}

open Mutex.Accept
open Mutex.Accept.Joined (Fixed Finishes)
open HostReserve.VC.Package.Echo.Parent (emptyObs root)

variable {rest after : Driver obs} {j : Nat} {u : HostBox.Memory obs} {z : Raw.Config Raw.Window}

variable {chain : Mutex.Chain} {tape : Race.Tape} {r : Mutex.Table} {x : Choices.State}
    {m : Mutex.Machine}

open Mutex.Accept.Nested.After.Minimum

open Mutex.Accept.Joined (Ordinary)

def qualify (bs : List UInt8) : Option (Schema.Program × Mutex.Chain) := do
  let (p,s) ← Joined.timedVerify bs
  guard (Echo.check p s)
  return (p,s)

def Bounded [Meaning] (p : Schema.Program) (f : Func) (c : Raw.Config Raw.Window) (t : Store)
    (o : Heap.Oracle) (m : Mutex.Machine) (tape : Race.Tape) :=
  let rel := run p f o m tape
  ∀ k y, Joined.Path rel (6,origin (original o) f c t) k y →
    k ≤ 32 + Race.turns o ∧ k ≤ 45 ∧ y.2 ≠ .refused ∧
    (∃ j, Joined.Path rel y j (destination o)) ∧
    ((∀ z, ¬rel y z) ↔ y = destination o) ∧
    (∀ why, y.2 = .jobs (.fault why) → why = .limit ∧ (o 0 && o 1) = true) ∧
    (∀ v, y.2 = .jobs (.exit v) → v = number 2 .U8 ∧ (o 0 && o 1) = false ∧
      ∀ store, Promises p f [] store v)

theorem ends [Meaning] (empty : f.ensures = [])
    (ok : Finishes (run p f o m tape) (destination o) (32 + Race.turns o)
      (6,origin (original o) f c t)) : Bounded p f c t o m tape := by
  intro k y path
  obtain ⟨bound,left⟩ := Joined.residual ok path
  obtain ⟨future,stop⟩ := Joined.terminal left
  have cost : Race.turns o ≤ 13 := by
    unfold Race.turns
    split
    · decide
    · split <;> decide
  have closed (no : ∀ n z u, y.2 ≠ .core n z u)
      (jobs : ∀ a, y.2 ≠ .jobs (.running a)) : y = destination o := by
    apply stop.mp
    rintro _ next
    cases next with
    | core => exact no _ _ _ rfl
    | setup move => cases move; exact jobs _ rfl
    | service move => cases move; exact jobs _ rfl
  refine ⟨bound,by omega,?_,future,stop,?_,?_⟩
  · intro bad
    have eq := closed (by simp [bad]) (by simp [bad])
    rw [eq] at bad
    contradiction
  · intro why bad
    have eq := closed (by simp [bad]) (by simp [bad])
    rw [eq,destination] at bad
    simp only [Decision.verdict] at bad
    split at bad <;> cases bad
    exact ⟨rfl,by assumption⟩
  · intro v result
    have eq := closed (by simp [result]) (by simp [result])
    rw [eq,destination] at result
    simp only [Decision.verdict] at result
    split at result <;> cases result
    exact ⟨rfl,Bool.eq_false_iff.mpr (by assumption),fun u => by simp [Promises,Raw.Full.Goal.Post,empty]⟩

theorem release (ok : qualify bs = some (p,chain)) :
    (∀ u, Raw.Represents bs u ↔ u = p) ∧ EchoProgram.Release p ∧
    (∃ model, Follows p model) ∧
    ∀ model, Follows p model → @Ordinary model p ∧
      ∃ f c t, @Joined.Execution model p chain f c t ∧
        ∀ o, Inventory (original o) f t chain.first.before.data ∧
          ∀ m tape, @Bounded model p f c t o m tape := by
  simp only [qualify,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,Prod.exists,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,_,timed,_,checked,eq1,eq2⟩ := ok
  subst_vars
  obtain ⟨unique,questions,existsModel,all⟩ := Joined.execution timed
  simp only [Joined.timedVerify,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at timed
  obtain ⟨prog,_,accepted,_,len,rfl,rfl⟩ := timed
  obtain ⟨dec,sig,verified,_⟩ := Joined.extract accepted
  refine ⟨unique,questions,existsModel,?_⟩
  intro model laws
  obtain ⟨ordinary,f,c,t,exec⟩ := all model laws
  have main := exec.contract
  simp only [Joined.mainSlot,main.slot,Option.any_some,Joined.header,Bool.and_eq_true,
    List.isEmpty_iff] at sig
  refine ⟨ordinary,f,c,t,exec,?_⟩
  intro o
  have first := fun m tape => opened (o := o) (m := m) (tape := tape) dec checked len
    main.slot main.first main.frame
  have input := first (Race.system prog (original o).tape o) (original o).tape
  refine ⟨input.1.owners,?_⟩
  intro m tape
  obtain ⟨_,k,lt,before⟩ := first m tape
  letI : Meaning := model
  exact ends sig.2.1.1.2
    (Joined.relax (before.finish (setup dec checked verified)) (by omega))

#print axioms ends
#print axioms release

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
