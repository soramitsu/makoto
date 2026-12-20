import LocalCReuseOverlap
import LocalCReuseLookupState

/-!
A completed registration changes the previously freed arena only
within the two current inputs. This covers gaps between allocations
and unused tails of earlier grants. The lookup preserves this boundary.
-/
namespace NativeProof.LocalCReuse
open LocalCFrame (Visible Memory Byte inside)
open LocalCEvaluation (Policy Eval Files Event)
open LocalCPrepare (Same used Untouched block event)
open LocalCRegrant (Counts Far)
open LocalCMove (Readable)
open LocalCTest (word)

def Unused (u : Memory) (a b : Nat) (key val : List Byte) :=
  ∀ j, 8192 ≤ j → j < 8208 → (j < a ∨ a+key.length ≤ j) →
    (j < b ∨ b+val.length ≤ j) → u j = .freed

variable {v : Visible} {m t u : Memory} {p : Policy} {f g : Files} {es : List Event}
  {base a b ins j : Nat} {key val : List Byte}

theorem unused (counts : Counts v m 0 base) (bound : base ≤ 2)
    (outside : word v m 880 4 = some 0) (flag : word v m 216 8 = some ins)
    (zero : word v m 7000 8 = some 0) (free : ∀ j, 8192 ≤ j → j < 8208 → m j = .freed)
    (plan : Plan a b key val) (kl : key.length ≤ 8) (vl : val.length ≤ 8)
    (skip : ins = 0 → val = []) (run : Eval p (pair v a b key val) m f () u g es) :
    Unused u a b key val := by
  obtain ⟨_,_,_,keyRun⟩ := firstPart run
  have room := (inputRoom outside keyRun).1
  obtain ⟨s,start,first⟩ := inputRun p counts (by decide) (by omega) outside
    plan.keyAt room kl (id := 6992) (dst := 24) ⟨by decide,by decide⟩
  have test : Same m s 216 8 := fun _ _ => keyFrame first (Or.inl (by unfold Fixed;omega))
  have off : Same m s 880 4 := fun _ _ => keyFrame first (Or.inl (by unfold Fixed;omega))
  have id : Same m s 7000 8 := fun _ _ => keyFrame first (Or.inr (by omega))
  have idx : used 0 key < 2 := by unfold used; split <;> decide
  obtain ⟨w,finish,last⟩ := valueRun p first.counts idx
    (by unfold used;split <;> omega) (test.wordAt flag) (off.wordAt outside) (id.wordAt zero)
    plan.valAt (valRoom free plan first) vl skip
  obtain ⟨_,chosen⟩ := (start.thenDo finish).exec
  obtain ⟨_,_,stop⟩ := afterFirst (chosen f) (LocalCHash.joinEval run .done)
  cases stop
  intro j lo hi left right
  rw [last.frame,first.frame,free j lo hi]
  all_goals
    unfold Spared Far Untouched block event
    simp only [inside]
    omega

theorem Unused.after (old : Unused m a b key val) (searched : Searched v m t ins key) :
    Unused t a b key val :=
  fun j lo hi left right => (searched.frame _ (by omega)).trans (old j lo hi left right)

theorem Unused.freedIff (old : Unused m a b key val) (r : Registered v m base a b key val)
    (lo : 8192 ≤ j) (hi : j < 8208) :
    m j = .freed ↔ (j < a ∨ a+key.length ≤ j) ∧ (j < b ∨ b+val.length ≤ j) := by
  refine ⟨fun free => ?_,fun away => old j lo hi away.1 away.2⟩
  have outside {ptr n : Nat} (live : Readable m ptr n) : j < ptr ∨ ptr+n ≤ j := by
    by_cases left : j < ptr
    · exact .inl left
    by_cases right : ptr+n ≤ j
    · exact .inr right
    obtain ⟨_,cell⟩ := live (j-ptr) (by omega)
    rw [Nat.add_sub_of_le (by omega : ptr ≤ j),free] at cell
    cases cell
  exact ⟨outside r.left.bytes,outside r.right.bytes⟩

run_cmd do
  checkNativeProofAxioms ``unused
  checkNativeProofAxioms ``Unused.after
  checkNativeProofAxioms ``Unused.freedIff

end NativeProof.LocalCReuse
