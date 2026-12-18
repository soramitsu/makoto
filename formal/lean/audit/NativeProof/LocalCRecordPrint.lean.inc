import LocalCBucketFinish

/-!
The stderr calls of record_inputs. Stream 3 is the harness's stderr,
distinct from the private streams 4 and 5. The return values are
discarded. The fputs operation uses the representative zero of its
successful return class. Failed output and journal exhaustion are
outside this fragment.
-/
namespace NativeProof.LocalCRecord
open LocalCFrame (Visible Memory)
open LocalCEvaluation (Tree Files Policy Event Eval Inserts matchesFiles chain)
open LocalCLookupIO (seq appendEval)
open LocalStdioForward (Piece Call Answer)
open LocalCPrint (Returns output format limit Allowed forwarding)
open LocalCTest (Read)

abbrev Code := Tree Unit

def Runs (m : Memory) (a b : Code) :=
  ∀ (p : Policy) (f g : Files), matchesFiles f g →
    ∃ r w es, Eval p a m f () m r es ∧ Eval p b m g () m w es ∧ matchesFiles r w ∧ w 5 = g 5

def discard (audit : Bool) (c : Call) (rc : Option Nat) (saved : Option (List Nat)) : Code :=
  chain (fun _ => .done ())
    (if audit then Tree.forward 3 c rc saved true Tree.done else Tree.send 3 c rc Tree.done)

def print (audit : Bool) (parts : List Piece) :=
  discard audit (.formatted parts) (some (output parts).length) (some (output parts))

def text (s : String) := s.toList.map Char.toNat
def noneValue (audit : Bool) := discard audit (.puts (text "null")) (some 0) none

def lead (id : Nat) : List Piece :=
  [.text (text "{\"key\":"),.decimal id,.text (text ",\"value\":")]

def number (id : Nat) : List Piece := [.decimal id]

variable {α : Type} {m : Memory} {v : Visible} {a b c d : Code} {id : Nat}

theorem Runs.seq (first : Runs m a b) (second : Runs m c d) :
    Runs m (LocalCLookupIO.seq a c) (LocalCLookupIO.seq b d) := by
  intro p f g io
  obtain ⟨r,w,es,left,right,same,privateFile⟩ := first p f g io
  obtain ⟨out,final,ns,raw,seen,matchOut,unchanged⟩ := second p r w same
  exact ⟨out,final,_,appendEval (k := fun _ => c) left raw,appendEval (k := fun _ => d) right seen,
    matchOut, unchanged.trans privateFile⟩

theorem runRead {r : Read α} {x : α} {k l : α → Code}
    (got : r.val v m = some x) (next : Runs m (k x) (l x)) :
    Runs m (r.emit v k) (r.emit v l) := by
  intro p f g io
  obtain ⟨out,w,es,raw,obs,same,last⟩ := next p f g io
  exact ⟨out,w,_,LocalCBucketEnd.readEval (k := k) got raw,
    LocalCBucketEnd.readEval (k := l) got obs,same,last⟩

theorem retainSeq (first : Inserts v a b) (second : Inserts v c d) :
    Inserts v (seq a c) (seq b d) := LocalCEvaluation.sequence first (fun _ => second)

theorem discardInserts (c : Call) (rc : Option Nat) (saved : Option (List Nat)) :
    Inserts v (discard false c rc saved) (discard true c rc saved) := by
  exact .forward (by decide) (fun _ => .done)

theorem paired {c : Call} {rc : Option Nat} {saved : Option (List Nat)} {bs : List Nat} {ans : Answer}
    (ret : Returns c rc saved bs ans) :
    Runs m (discard false c rc saved) (discard true c rc saved) := by
  intro p f g io
  obtain ⟨_,_,obs,out,raw,same⟩ := forwarding (fun _ => true) p m (d := 3) (by decide) io ret
  exact ⟨out,_,_,appendEval (k := fun _ => .done ()) raw .done,
    appendEval (k := fun _ => .done ()) obs .done,same,rfl⟩

theorem printed (parts : List Piece) (valid : ∀ x ∈ parts, Allowed x)
    (small : limit parts < 4096) : Runs m (print false parts) (print true parts) :=
  paired (.formatted (format valid).1 (Nat.lt_of_le_of_lt (format valid).2.2 small))

theorem firstCall (bound : id ≤ 2) : Runs m (print false (lead id)) (print true (lead id)) := by
  apply printed
  · intro x hx
    simp only [lead,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · simp [Allowed,text]
    · simp only [Allowed]; omega
    · simp [Allowed,text]
  · simp [limit,lead,LocalCPrint.width,text]

theorem secondCall (bound : id ≤ 2) : Runs m (print false (number id)) (print true (number id)) := by
  apply printed
  · intro x hx
    have eq : x = .decimal id := by simpa [number] using hx
    rw [eq,Allowed]
    omega
  · simp [limit,number,LocalCPrint.width]

theorem nullCall (m : Memory) : Runs m (noneValue false) (noneValue true) :=
  paired (.puts 0 (by simp [text]) (by decide))

run_cmd do
  checkNativeProofAxioms ``Runs.seq
  checkNativeProofAxioms ``runRead
  checkNativeProofAxioms ``retainSeq
  checkNativeProofAxioms ``discardInserts
  checkNativeProofAxioms ``paired
  checkNativeProofAxioms ``printed
  checkNativeProofAxioms ``firstCall
  checkNativeProofAxioms ``secondCall
  checkNativeProofAxioms ``nullCall

end NativeProof.LocalCRecord
