import LocalCReuseLookupState
import LocalCDirectEnter
import LocalCExit
import LocalCSnapshotSilent

/-!
The second lookup uses the new input object and the empty table left
by a refusal. Its journal starts at the number of grants on this row.
No freshness assumption on the original lookup log is needed here.
-/
namespace NativeProof.LocalCReuse
open LocalCFrame (Visible Memory Byte)
open LocalCEvaluation (Files Policy Eval Inserts matchesFiles)
open LocalCPrepare (Static count clockAt emptyAnswer)
open LocalCEntry (x)
open LocalCEnter (audit audit_eq)
open LocalCLookup (program Schedule)
open LocalCGuardLog (Difference)
open LocalCSnapshot (bytes silent)
open LocalCTest (word)
open LocalCTableInit (Zero)

attribute [local irreducible] LocalCImages.scalar LocalCHash.selected LocalCDecision.data

variable {v : Visible} {m : Memory} {f g : Files}
  {delta : Difference} {ins base a : Nat} {key val : List Byte}

theorem secondLookup (p : Policy) (o : Schedule) (io : matchesFiles f g)
    (different : ∀ a b, a ≠ b → delta a b ≠ 0) (s : Static v m)
    (flag : word v m 216 8 = some ins) (limit : ins ≤ 1)
    (row : word v m 6960 8 = some 2) (tick : word v m 888 8 = some (count key val))
    (outside : word v m 880 4 = some 0) (table : Zero m 64 96) (owners : Zero m 256 608)
    (obj : Object v m 0 base a 6992 24 key) :
    Inserts v (program v x o) (audit v o (secondClock key val) delta) ∧
    ∃ t out es, Searched v m t ins key ∧ matchesFiles f out ∧
      Eval p (program v x o) m f () t f es ∧
      Eval p (audit v o (secondClock key val) delta) m g () t out es ∧
      bytes 2 es = [] ∧ bytes 3 es = [] := by
  obtain ⟨entry,tail,slot,info⟩ := LocalCEntry.initial (lookupInput s flag obj) table owners
  have room : LocalCLookup.Room m x ins := by
    intro _ _ _
    rw [info]
    decide
  have eq := secondClockRead row tick outside
  have now : LocalCGuardLog.Lookup (clockAt m) true := eq.symm ▸ secondAllowed key val
  obtain ⟨_,added,_,j,t,out,es,found,same,state,raw,ran⟩ :=
    LocalCLookup.checked p o io now (by rw [eq]; simp [secondClock]) different entry tail room
  rw [LocalCLookup.projection,audit_eq,eq] at added
  rw [LocalCLookup.projection] at raw
  rw [audit_eq,eq] at ran
  obtain ⟨frame,mapped⟩ := LocalCExit.preserved entry tail room raw
  have bound := found.bounds.2
  rw [info] at bound
  have pos : j = 0 := Nat.eq_zero_of_le_zero bound
  subst j
  exact ⟨added,t,out,es,⟨emptyAnswer slot info limit state,frame,mapped⟩,same,raw,ran,
    silent added ran io same (by decide),silent added ran io same (by decide)⟩

run_cmd checkNativeProofAxioms ``secondLookup

end NativeProof.LocalCReuse
