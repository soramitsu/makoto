import LocalCReleaseIdsTrace
import LocalCPrepare

/-!
Interleave exact retained traces with the three public counter stores.
Record the effect selected by evaluate, including the final assignment
to field_count even though that count was already zero.
-/
namespace NativeProof.LocalCSnapshot
open LocalCFrame (Visible Memory Effect)
open LocalCEvaluation (Event Policy Files Eval Inserts matchesFiles)
open LocalCHash (write storeEval joinEval joinInserts readEvent)
open LocalCPrepare (Static Updated assign assignInserts)
open LocalCRecord (Code)
open LocalCReleaseIds (Trace)
open LocalCLookupIO (seq)
open LocalCTest (word)

structure Step (v : Visible) (p : Policy) (m u : Memory) (a b : Code) (es : List Event) : Prop where
  added : Inserts v a b
  exec : ∀ f g, matchesFiles f g →
    ∃ h w, Eval p a m f () u h es ∧ Eval p b m g () u w es ∧ matchesFiles h w ∧ w 5 = g 5

variable {v : Visible} {p : Policy} {m u t : Memory} {a b q r : Code}
  {es ns : List Event} {addr : Nat}

theorem Step.readOnly (ins : Inserts v a b) (trace : Trace m a b es) :
    Step v p m m a b es := ⟨ins,trace p⟩

theorem Step.thenDo (left : Step v p m u a b es) (right : Step v p u t q r ns) :
    Step v p m t (seq a q) (seq b r) (es ++ ns) := by
  refine ⟨joinInserts left.added right.added,?_⟩
  intro f g io
  obtain ⟨h,w,raw,meas,out,old⟩ := left.exec f g io
  obtain ⟨j,k,pre,post,last,keep⟩ := right.exec h w out
  exact ⟨j,k,joinEval raw pre,joinEval meas post,last,keep.trans old⟩

def cleared (addr : Nat) (e : Effect) : List Event := [.access (write addr 0) e]

theorem clear (p : Policy) (s : Static v m) (space : addr+8 ≤ 8192) :
    ∃ u e, Updated v m u addr 0 ∧
      Step v p m u (assign v addr 0) (assign v addr 0) (cleared addr e) := by
  obtain ⟨u,e,w⟩ := LocalCHash.assign (s.pub (a := addr) (by omega)) (s.space space)
    (x := 0) (by decide)
  exact ⟨u,e,⟨w.written,w.same⟩,assignInserts ..,fun f g io =>
    ⟨f,g,storeEval w .done,storeEval w .done,io,rfl⟩⟩

def fieldGuard (v : Visible) : Code :=
  LocalCHash.load v 4384 8 fun n => if n = 0 then .done () else .stop

theorem fieldTest (p : Policy) (empty : word v m 4384 8 = some 0) :
    Step v p m m (fieldGuard v) (fieldGuard v) [readEvent m 4384 8] := by
  apply Step.readOnly
  · apply LocalCHash.loadInserts
    intro n
    split
    · exact .done
    · exact .stop
  · unfold fieldGuard
    apply Trace.read empty
    exact Trace.done

run_cmd do
  checkNativeProofAxioms ``Step.readOnly
  checkNativeProofAxioms ``Step.thenDo
  checkNativeProofAxioms ``clear
  checkNativeProofAxioms ``fieldTest

end NativeProof.LocalCSnapshot
