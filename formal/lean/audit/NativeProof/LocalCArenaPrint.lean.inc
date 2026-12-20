import LocalCArenaJournal
import LocalCReleaseIdsTrace

/-!
Read the named fields of ArenaEvent e = events[i]. A by-value binding
uses the tag and the 24 contiguous bytes of the three words, skipping
padding. The character and three decimal conversions belong to a single
call. After a release only the recorded uintptr_t is used.
-/
namespace NativeProof.LocalCArena
open LocalCFrame (Visible Memory Byte Cell window)
open LocalCPrepare (event heap fields Static)
open LocalCEvaluation (Inserts Event)
open LocalCRecord (Code text discardInserts)
open LocalCPrint (Allowed format output limit width)
open LocalCReleaseIds (Trace)
open LocalCHash (encode decoded readEvent readEffect perform performInserts)
open LocalCTest (little)
open LocalStdioForward (Piece)
open LocalCInput (Write)

def parts (op id ptr size : Nat) : List Piece :=
  [.char op,.text (text " "),.decimal id,.text (text " "),.decimal ptr,
    .text (text " "),.decimal size,.text (text "\n")]

def pieces (e : Line) := parts e.op.val (e.index+1) (heap e.index) e.size

def emit (audit : Bool) (op body : List Byte) : Code :=
  LocalCRecord.print audit (parts (little op) (little (body.take 8))
    (little ((body.drop 8).take 8)) (little (body.drop 16)))

def printAt (v : Visible) (audit : Bool) (t : Nat) : Code :=
  perform v (.load (event t) 1) fun tag =>
    perform v (.load (event t+8) 24) fun body => emit audit tag.reads body.reads

def sent (e : Line) : Event :=
  .output 3 (.formatted (pieces e)) (.value (output (pieces e)).length)

def actions (m : Memory) (t : Nat) (e : Line) :=
  [readEvent m (event t) 1,readEvent m (event t+8) 24,sent e]

variable {v : Visible} {m : Memory} {t : Nat} {e : Line}

theorem printInserted (v : Visible) (t : Nat) : Inserts v (printAt v false t) (printAt v true t) :=
  performInserts fun _ => performInserts fun _ => discardInserts ..

theorem fits (small : e.index < 2) (bound : e.size ≤ 8) :
    LocalStdioForward.render (pieces e) = some (output (pieces e)) ∧
      (output (pieces e)).length < 4096 := by
  have valid : ∀ x ∈ pieces e, Allowed x := by
    intro x hx
    simp only [pieces,parts,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | (simp only [Allowed,heap]; omega) | simp [Allowed,text]
  have len : limit (pieces e) < 4096 := by simp [pieces,parts,limit,width,text]
  exact ⟨(format valid).1,Nat.lt_of_le_of_lt (format valid).2.2 len⟩

theorem decode (audit : Bool) (small : e.index < 2) (bound : e.size ≤ 8) :
    emit audit [e.op] (fields (e.index+1) (heap e.index) e.size) =
      LocalCRecord.print audit (pieces e) := by
  have op : little [e.op] = e.op.val := by simp [little]
  change LocalCRecord.print audit (parts (little [e.op]) (little (encode (e.index+1)))
    (little (encode (heap e.index))) (little (encode e.size))) = _
  rw [op,decoded (by omega),decoded (by unfold heap;omega),decoded (by omega)]
  rfl

theorem printed (s : Static v m) (range : t < 4) (record : Entry m t e.op e.index e.size)
    (small : e.index < 2) (bound : e.size ≤ 8) :
    Trace m (printAt v false t) (printAt v true t) (actions m t e) := by
  have tag : Write m m (event t) [e.op] := by
    refine ⟨?_,fun _ _ => rfl⟩
    simp [window,List.range_succ,record.tag]
  have body : Write m m (event t+8) (fields (e.index+1) (heap e.index) e.size) :=
    ⟨record.data,fun _ _ => rfl⟩
  have label : (readEffect m (event t) 1).reads = [e.op] := tag.bytes
  have words : (readEffect m (event t+8) 24).reads =
      fields (e.index+1) (heap e.index) e.size := body.bytes
  unfold printAt actions
  refine Trace.fetch (k := fun op => perform v (.load (event t+8) 24) fun b => emit false op b.reads)
    (l := fun op => perform v (.load (event t+8) 24) fun b => emit true op b.reads)
    (n := 1) (s.pub (by unfold event;omega)) tag.live ?_
  refine Trace.fetch (k := emit false _) (l := emit true _) (n := 24)
    (s.pub (by unfold event;omega)) body.live ?_
  rw [label,words,decode false small bound,decode true small bound]
  exact Trace.send (.formatted (fits small bound).1 (fits small bound).2)

run_cmd do
  checkNativeProofAxioms ``printInserted
  checkNativeProofAxioms ``fits
  checkNativeProofAxioms ``decode
  checkNativeProofAxioms ``printed

end NativeProof.LocalCArena
