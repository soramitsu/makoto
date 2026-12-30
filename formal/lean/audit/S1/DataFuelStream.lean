import DataFuelCalls
import DataSubsetCert
import DataPackage

/-! Run the checked call engine on canonical bytes and an arbitrary
    input stream. A completed package check at any parser budget
    determines the program used by the entry and the bytes' meaning.
    The interpreter retains its own step, stack and driver limits. -/
namespace Makoto.S1.Raw.Full.Calls
open Schema Goal
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

def streamedEntry (bytes : List UInt8) (fid : Nat) (args : List Value) (b : Budget)
    (n : Nat) (input : Oracle) : Result :=
  match Subset.readCore bytes with
  | some p => enter p fid args b n input
  | none => .rejected .invalid 0 0

variable {bytes : List UInt8} {p : Program} {f : Func} {k i n : Nat}
    {args : List Value} {b : Budget} {input : Oracle} {code : Block}

theorem streamRead (ok : decodeAt k bytes = some p) :
    streamedEntry bytes i args b n input = enter p i args b n input := by
  rw [streamedEntry,Subset.readExact,decodeAll_iff.mpr ⟨k,ok⟩]

theorem streamOriginal (ok : decode bytes = some p) :
    streamedEntry bytes i args b n input = entry bytes i args b n input := by
  rw [streamRead (k := 256) ok,entry,ok]

theorem streamDefault :
    streamedEntry bytes i args b n noInput = entryAt bytes.length bytes i args b n := by
  rw [streamedEntry,Subset.readExact,entryAt,decodeStable (Nat.le_refl _)]
  cases decodeAll bytes <;> rfl

variable {α : Type} {route : Package.Replay α} {rows : List (List α)}

theorem verifiedEntry (passed : Package.verifyAt route k bytes rows = some p) :
    (∀ q, Represents bytes q ↔ q = p) ∧
    ∀ i args b n input, streamedEntry bytes i args b n input = enter p i args b n input := by
  simp only [Package.verifyAt,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at passed
  obtain ⟨_,read,_,_,rfl⟩ := passed
  exact ⟨uniqueAt read,fun _ _ _ _ _ => streamRead read⟩

theorem verifiedRuns [Meaning] (passed : Package.verifyAt route k bytes rows = some p)
    (index : p.fns[i]? = some f) (body : f.body = some code)
    (good : Static.Admissible p f args) (pre : Requires p f args) (input : Oracle) :
    (∀ b n, (∃ out, streamedEntry bytes i args b n input = .success out ∧
      Promises p f args out.memory.live.store out.value ∧ Ensures p i args b n out input) ∨
      ∃ site ticks, streamedEntry bytes i args b n input = .rejected .limit site ticks) ∧
    (f.mayDiverge = false → ∃ depth steps, ∀ b : Budget, depth ≤ b.depth → steps ≤ b.steps →
      ∀ n, rank b (⟨Raw.start machine i code,[],0⟩ : Config Window) < n →
        ∃ out, streamedEntry bytes i args b n input = .success out ∧
          Promises p f args out.memory.live.store out.value ∧ Ensures p i args b n out input) := by
  simp only [(verifiedEntry passed).2]
  exact (Package.correct passed).2 i f code args input index body good pre

#print axioms streamRead
#print axioms streamOriginal
#print axioms streamDefault
#print axioms verifiedEntry
#print axioms verifiedRuns
end Makoto.S1.Raw.Full.Calls
