import HostOrdinary
import DataPackage

/-! The finite Core table already supplies preconditions, promises
    and termination thresholds for its ordinary fragment. Lift those
    results unchanged to the conditions and mixed interpreter. -/
namespace Makoto.S1.HostLive.Machine.VC.Finite
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable [Raw.Full.Goal.Meaning]
  {p : Schema.Program} {i : Nat} {f : Func} {code : Raw.Block}
  {args : List Raw.Full.Value} {input : Calls.Oracle} {w : Effects.World}
  {obs : Obs} {b : Raw.Budget} {n : Nat}

def promise (args : List Raw.Full.Value) (w : Effects.World) : Contract :=
  fun p f _ m u v => u = w ∧ Promises p f args m.live.store v

def settled (check : Judgment) (p : Schema.Program) : Prop :=
  ∀ i (f : Func) (code : Raw.Block), p.fns[i]? = some f → f.body = some code →
    ∀ args, Static.Admissible p f args → Requires p f args →
      (∀ input obs w (b : Raw.Budget), 0 < b.depth → ∀ n,
        check p i args input obs w b n true (promise args w)) ∧
      (f.mayDiverge = false → ∀ input, ∃ depth steps, ∀ b : Raw.Budget,
        0 < b.depth → depth ≤ b.depth → steps ≤ b.steps →
        ∀ n, Raw.rank b (⟨Raw.start Raw.machine i code,[],0⟩ : Raw.Config Raw.Window) < n →
        ∀ obs w, check p i args input obs w b n false (promise args w))

theorem generated (decl : NoHostBodies p = true) (verified : Package.Correct p) :
    settled conditions p := by
  intro i f code idx body args good pre
  constructor
  · intro input obs w b depth n
    apply liftEntry decl depth idx
    rcases (verified i f code args input idx body good pre).1 b n with
      ⟨out,ran,ok,_⟩ | ⟨site,ticks,ran⟩
    · rw [ran]
      exact ⟨rfl,ok⟩
    · rw [ran]
      exact ⟨rfl,rfl⟩
  · intro finite input
    obtain ⟨depth,steps,all⟩ := (verified i f code args input idx body good pre).2 finite
    refine ⟨depth,steps,fun b pos room time n fuel obs w => ?_⟩
    obtain ⟨out,ran,ok,_⟩ := all b room time n fuel
    apply liftEntry decl pos idx
    rw [ran]
    exact ⟨rfl,ok⟩

theorem sound (ok : settled conditions p) : settled satisfies p := by
  have eq : conditions = satisfies := by
    funext p i args input obs w b n limit post
    exact propext functionIff
  rwa [← eq]

def check {α : Type} (r : Package.Replay α) (fuel : Nat) (bytes : List UInt8)
    (rows : List (List α)) : Option Schema.Program := do
  let p ← Package.verifyAt r fuel bytes rows
  guard (NoHostBodies p)
  return p

theorem correct {α : Type} {r : Package.Replay α} {fuel : Nat} {bytes : List UInt8}
    {rows : List (List α)} (ok : check r fuel bytes rows = some p) :
    (∀ q, Raw.Represents bytes q ↔ q = p) ∧ Package.Correct p ∧
      settled conditions p ∧ settled satisfies p := by
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨q,read,_,bodyless,rfl⟩ := ok
  obtain ⟨unique,valid⟩ := Package.correct read
  have goals := generated bodyless valid
  exact ⟨unique,valid,goals,sound goals⟩

#print axioms correct
end Makoto.S1.HostLive.Machine.VC.Finite
