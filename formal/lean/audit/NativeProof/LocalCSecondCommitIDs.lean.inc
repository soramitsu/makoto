import LocalCCommit
import LocalCReuseObject

/-!
The owner table stores both input IDs as one aggregate. Use the
bytes actually loaded at 6992, allowing a serial carried across
rows. Empty inputs still contribute a zero word.
-/
namespace NativeProof.LocalCSecondGrant
open LocalCFrame (Visible Memory Byte inside window value)
open LocalCEvaluation (Policy Inserts)
open LocalCPrepare (Static Run Same used bumped bumpInserts)
open LocalCReuse (idOf)
open LocalCMove (Readable)
open LocalCHash (encode encodeSize perform readEffect wordLoad loadInserts)
open LocalCImages (Code)
open LocalCTest (word)
open LocalCBucketEnd (initializedWord)
open LocalCCommit (original incoming incomingInserts write writeInserts)
open LocalCEntry (Stamp Words Written placed)
open LocalCInput (put putInserts)

def ids (base : Nat) (key val : List Byte) :=
  encode (idOf base key) ++ encode (idOf (used base key) val)

theorem width (base : Nat) (key val : List Byte) : (ids base key val).length = 16 := by
  simp [ids,encodeSize]

variable {m t u : Memory} {v : Visible} {p : Policy} {k : List Byte → Code}
  {a id base : Nat} {key val : List Byte}

theorem incomingRun (stat : Static v m)
    (left : word v m 6992 8 = some (idOf base key))
    (right : word v m 7000 8 = some (idOf (used base key) val))
    (added : ∀ xs, Inserts v (k xs) (k xs))
    (next : Run v p (k (ids base key val)) m t) :
    Run v p (incoming v k) m t := by
  have live : Readable m 6992 16 := by
    intro i hi
    by_cases lo : i < 8
    · exact (initializedWord left).1 i lo
    rw [show 6992+i = 7000+(i-8) by omega]
    exact (initializedWord right).1 (i-8) (by omega)
  have joined : window m ⟨6992,16⟩ = window m ⟨6992,8⟩ ++ window m ⟨7000,8⟩ := by rfl
  have eq : (window m ⟨6992,16⟩).map value = ids base key val := by
    rw [joined,List.map_append,original left,original right,ids]
  rw [← eq] at next
  obtain ⟨es,ran⟩ := next.exec
  obtain ⟨ok,step,same,_⟩ := wordLoad (LocalCAggregate.publicWord (stat.pub (by decide)) live)
  refine ⟨incomingInserts added,.access (.load 6992 16) (readEffect m 6992 16) :: es,?_⟩
  intro f
  rw [incoming,perform,if_pos ok]
  apply LocalCEvaluation.Eval.access step
  rw [same]
  exact ran f

theorem appended (p : Policy) (stat : Static v m)
    (ptr : word v m 48 8 = some a) (lo : 256 ≤ a) (hi : a+40 ≤ 864)
    (left : word v m 6992 8 = some (idOf base key))
    (right : word v m 7000 8 = some (idOf (used base key) val))
    (stamp : Stamp v m u a id) :
    ∃ t, Run v p (LocalCCommit.append v) u t ∧
      Written v m t a id (a+24) (ids base key val) := by
  have keep {b : Nat} (far : b+8 ≤ a ∨ a+24 ≤ b) : Same m u b 8 :=
    fun _ _ => stamp.frame _ (by simp only [inside];omega)
  have owner := (keep (b := 48) (by omega)).wordAt ptr
  obtain ⟨r,update,inc⟩ := bumped p stamp.words.length (by decide) true
  have final := stat.after (stamp.map.trans update.map)
  obtain ⟨t,last,w⟩ := placed (bs := ids base key val) p
    (final.pub (a := a+24) (by rw [width];omega)) (final.space (by rw [width];omega))
  have saved : Words v r a id 1 :=
    ⟨(update.keep (by omega)).wordAt stamp.words.head,update.got,
      (update.keep (by omega)).wordAt stamp.words.capacity⟩
  refine ⟨t,?_,saved.after (w.same (Or.inl (Nat.le_refl _))),w.image,
    stamp.map.trans (update.map.trans (LocalCPrepare.mapped w)),?_⟩
  · apply incomingRun (stat.after stamp.map)
      ((keep (b := 6992) (by omega)).wordAt left) ((keep (b := 7000) (by omega)).wordAt right)
      (writeInserts v)
    unfold write
    apply Run.read owner (fun _ => loadInserts fun _ => bumpInserts fun _ => putInserts ..)
    apply Run.read owner (fun _ => bumpInserts fun _ => putInserts ..)
    exact inc (k := fun old => put v (a+24+old*16) (ids base key val)) (fun _ => putInserts ..) last
  · intro j outside away
    have same := update.frame j (by simp only [inside] at outside ⊢;omega)
    exact (w.frame j away).trans (same.trans (stamp.frame j outside))

run_cmd do
  checkNativeProofAxioms ``width
  checkNativeProofAxioms ``incomingRun
  checkNativeProofAxioms ``appended

end NativeProof.LocalCSecondGrant
