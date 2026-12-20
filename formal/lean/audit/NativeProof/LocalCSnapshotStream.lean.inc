import LocalCSnapshotBytes

/-!
Recover the logical stream directly from a completed measured run.
The insertion proof confines logs to private streams, even if the
log itself makes a successful public-looking library call. Bypassed
block submissions add no bytes. A successful library result supplies
the payload, so no evaluation uses the fallback for a failed format.
-/
namespace NativeProof.LocalCSnapshot
open LocalCFrame (Visible Memory)
open LocalCEvaluation (Tree Eval Event Inserts Files Policy put matchesFiles)
open LocalStdioEffects (Stream logical write flush)
open LocalStdioForward (Answer Call payload bypass library checked)

variable {α : Type} {v : Visible} {p : Policy} {q r : Tree α} {x : α}
  {m u : Memory} {f g h w : Files} {d : Nat} {es : List Event}
  {s t : Stream} {c : Call} {rc : Option Nat} {bs : List Nat} {a : Answer}
  {copy hook : Option (List Nat)} {late : Bool}

theorem supplied (got : library c rc = some (bs,a)) : payload c = some bs := by
  unfold library at got
  obtain ⟨xs,read,next⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp next
  cases c <;> simp [bind,pure] at more <;> grind

theorem streamStep (got : checked p s c rc copy late = .done t a hook) :
    logical t = logical s ++ (if bypass c then [] else (payload c).getD []) := by
  unfold checked at got
  split at got
  · contradiction
  · split at got
    · contradiction
    · rename_i data answer ok
      have rendered := supplied ok
      split at got
      · rename_i skip
        cases got
        simp [skip]
      · rename_i active
        simp only [(LocalStdioEffects.position p s data).2.2] at got
        split at got
        · cases got
          simp [active,rendered,write,flush,logical,List.append_assoc]
        · contradiction

theorem written (ins : Inserts v q r) (exec : Eval p r m g x u w es) (pub : d < 4) :
    logical (w d) = logical (g d) ++ bytes d es := by
  induction ins generalizing m g es with
  | done =>
    cases exec
    simp [bytes]
  | stop => cases exec
  | access _ _ ih =>
    cases exec with
    | access _ next =>
      have tail := ih _ next
      exact tail
  | probe _ _ ih =>
    cases exec with
    | probe _ next => exact ih _ next
  | @forward tag c rc copy late k l _ _ ih =>
    cases exec with
    | @forward _ _ _ _ _ _ _ _ out ans hook _ _ _ _ got next =>
      rw [ih ans next]
      by_cases eq : d = tag
      · subst d
        simp [put,bytes,part,streamStep got,List.append_assoc]
      · simp [put,bytes,part,eq]
  | @log _ tag _ _ _ _ _ priv _ ih =>
    cases exec with
    | log _ next =>
      have ne : d ≠ tag := by omega
      simpa only [put,if_neg ne] using ih _ next

theorem writtenBoth (ins : Inserts v q r) (exec : Eval p r m g x u w es)
    (before : matchesFiles f g) (after : matchesFiles h w) (pub : d < 4) :
    logical (h d) = logical (f d) ++ bytes d es ∧
    logical (w d) = logical (g d) ++ bytes d es := by
  have done := written ins exec pub
  refine ⟨?_,done⟩
  rw [← before d pub,← after d pub] at done
  simpa [logical,flush] using done

run_cmd do
  checkNativeProofAxioms ``supplied
  checkNativeProofAxioms ``streamStep
  checkNativeProofAxioms ``written
  checkNativeProofAxioms ``writtenBoth

end NativeProof.LocalCSnapshot
