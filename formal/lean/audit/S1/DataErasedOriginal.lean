import DataErasedTruth
import DataErasedForallVerify

/-! The original program's source contracts and ownership guarantee
    for every selected terminating entry of an accepted function table.
    Both the inputs and result have the types in that entry. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def assemble (rule : Calls.Rule) (bs : List UInt8) (keep : Nat → Bool)
    (level : Nat → Nat) (fuel : Nat) : Option (Program × Rows) := do
  let p ← Erased.read bs
  let rows ← inspect rule (retain p keep) level fuel
  return (p,rows)

def verifyEntries (bs : List UInt8) (keep : Nat → Bool) (level : Nat → Nat) (fuel : Nat) :
    Option (Program × Rows) := do
  let (p,rows) ← assemble (Calls.sureWith true) bs keep level fuel
  guard (wide p = wide (table (retain p keep)))
  guard (Universal.complete rows)
  return (p,rows)

/-- Verify every body, including its direct calls and the proof-only steps.
    The level vector orders calls to other functions. -/
def verifyAll (bs : List UInt8) (level : Nat → Nat) (fuel : Nat) : Option (Program × Rows) := do
  let (p,rows) ← verifyEntries bs (fun _ => true) level fuel
  guard (p.fns.any (·.body.isSome))
  guard (p.fns.all (fun f => f.body.isNone || !f.mayDiverge))
  return (p,rows)

variable [Meaning] {p : Program} {bs : List UInt8} {rows : Rows}
    {keep : Nat → Bool} {level : Nat → Nat} {fuel : Nat}

def Returns (bs : List UInt8) (p : Program) (i : Nat) (f : Func) (code : Block)
    (args : List Value) : Prop :=
  ∃ depth steps, ∀ b : Budget, depth ≤ b.depth → steps ≤ b.steps → ∀ n,
    rank b (first i code) < n →
      ∃ out, Calls.entryAt (bs.length+1) bs i args b n = .success out ∧
        Promises p f args out.memory.live.store out.value ∧ Calls.Ensures p i args b n out

def Entries (bs : List UInt8) (p : Program) (keep : Nat → Bool) : Prop :=
  ∀ i f code args, keep i = true → p.fns[i]? = some f → f.body = some code →
    f.mayDiverge = false → Static.Admissible p f args → Requires p f args →
    Returns bs p i f code args

theorem entries {rule : Calls.Rule} (law : Goal.Lawful rule)
    (ok : assemble rule bs keep level fuel = some (p,rows))
    (version : wide p = wide (table (retain p keep))) (valid : All p rows) :
    Entries bs p keep := by
  have h : Compatible p (table (retain p keep)) := ⟨rfl,version⟩
  simp only [assemble,exactRead,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,read,_,inspect',same,made⟩ := ok
  rw [same] at read inspect'
  rw [made] at inspect'
  intro i f code args chosen idx body finite good pre
  obtain ⟨d,t,ready⟩ := totalTable law inspect' ((h.all rows).mp valid) (selected idx chosen)
    body finite (admissible good) ((h.pre f args).mp pre) Calls.noInput
  refine ⟨d,t,fun b depth steps n rank' => ?_⟩
  obtain ⟨out,ran,post⟩ := ready b depth steps n rank'
  have done := Calls.Extend.enter (retained p keep) ran
  exact ⟨out,by rw [Calls.entryRead read]; exact done,(h.post f args _ _).mpr post,Calls.ensured done⟩

theorem originalVerified (ok : verifyEntries bs keep level fuel = some (p,rows)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ All p rows ∧ Entries bs p keep := by
  simp only [verifyEntries,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨⟨p,rows⟩,made,_,same,_,yes,rfl,rfl⟩ := ok
  have valid : All p rows := Universal.allRows yes
  refine ⟨?_,valid,entries (Calls.sureWithLend true) made same valid⟩
  simp only [assemble,exactRead,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at made
  obtain ⟨_,read,_,_,rfl,rfl⟩ := made
  exact Raw.uniqueAt read

theorem allVerified (ok : verifyAll bs level fuel = some (p,rows)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ All p rows ∧
      ∀ i f code args, p.fns[i]? = some f → f.body = some code →
        Static.Admissible p f args → Requires p f args → Returns bs p i f code args := by
  simp only [verifyAll,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨⟨p,rows⟩,made,_,_,_,finite,rfl,rfl⟩ := ok
  obtain ⟨bytes,valid,all⟩ := originalVerified made
  refine ⟨bytes,valid,fun i f code args idx body => all i f code args rfl idx body ?_⟩
  simpa [body] using List.all_eq_true.mp finite f (List.mem_of_getElem? idx)

#print axioms allVerified
#print axioms entries
#print axioms originalVerified
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table
