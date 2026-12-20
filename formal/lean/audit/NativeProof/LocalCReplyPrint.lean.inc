import LocalCRecordPrint

/-!
The first successful insertion sends two calls on stderr (channel 3)
and four calls on stdout (channel 2). Keep each formatting call separate,
including printf("null") on stdout and fputs("null", stderr). The selected
strings for the zero error tag are "false" and "ok".
-/
namespace NativeProof.LocalCReply
open LocalCFrame (Memory Visible)
open LocalCEvaluation (Tree Inserts chain)
open LocalCLookupIO (appendEval)
open LocalStdioForward (Piece)
open LocalCPrint (Allowed output format limit forwarding)
open LocalCRecord (Code Runs text number)

def stdout (audit : Bool) (ps : List Piece) : Code :=
  let c := LocalStdioForward.Call.formatted ps
  let rc := some (output ps).length
  chain (fun _ => .done ())
    (if audit then Tree.forward 2 c rc (some (output ps)) true Tree.done else Tree.send 2 c rc Tree.done)

def status (request grant : Nat) : List Piece :=
  [.text (text ",\"request\":"), .decimal request, .text (text ",\"grant\":"), .decimal grant,
    .text (text ",\"error\":"), .text (text "false"), .text (text ",\"previous\":")]

def attempts (request : Nat) : List Piece :=
  [.text (text "{\"attempts\":"), .decimal (if request = 0 then 0 else 1),
    .text (text ",\"requests\":[")]

def reply : List Piece :=
  [.text (text "],\"reply\":\""), .text (text "ok"), .text (text "\",\"previous\":")]

def absent : List Piece := [.text (text "null")]

variable {m : Memory} {v : Visible} {i : Nat}

theorem sent (ps : List Piece) : Inserts v (stdout false ps) (stdout true ps) :=
  .forward (by decide) (fun _ => .done)

theorem formatted (ps : List Piece) (valid : ∀ x ∈ ps, Allowed x) (fits : limit ps < 4096) :
    Runs m (stdout false ps) (stdout true ps) := by
  intro p f g io
  have ret := LocalCPrint.Returns.formatted (format valid).1
    (Nat.lt_of_le_of_lt (format valid).2.2 fits)
  obtain ⟨_,_,obs,out,raw,same⟩ := forwarding (fun _ => true) p m (d := 2) (by decide) io ret
  exact ⟨out,_,_,appendEval (k := fun _ => .done ()) raw .done,
    appendEval (k := fun _ => .done ()) obs .done,same,rfl⟩

theorem reported (bound : i ≤ 2) :
    Runs m (LocalCRecord.print false (status 48 (i+1)))
      (LocalCRecord.print true (status 48 (i+1))) := by
  apply LocalCRecord.printed
  · intro x hx
    simp only [status,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | (simp only [Allowed]; omega) | simp [Allowed,text]
  · simp [limit,status,LocalCPrint.width,text]

theorem header (m : Memory) : Runs m (stdout false (attempts 48)) (stdout true (attempts 48)) := by
  apply formatted
  · intro x hx
    simp only [attempts,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl <;> simp [Allowed,text]
  · simp [limit,attempts,LocalCPrint.width,text]

theorem amount (m : Memory) : Runs m (stdout false (number 48)) (stdout true (number 48)) := by
  apply formatted
  · intro x hx
    have eq : x = .decimal 48 := by simpa [number] using hx
    rw [eq,Allowed]
    decide
  · simp [limit,number,LocalCPrint.width]

theorem result (m : Memory) : Runs m (stdout false reply) (stdout true reply) := by
  apply formatted
  · intro x hx
    simp only [reply,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl <;> simp [Allowed,text]
  · simp [limit,reply,LocalCPrint.width,text]

theorem previous (m : Memory) : Runs m (stdout false absent) (stdout true absent) := by
  apply formatted
  · intro x hx
    simp only [absent,List.mem_cons,List.not_mem_nil,or_false] at hx
    subst x
    simp [Allowed,text]
  · simp [limit,absent,LocalCPrint.width,text]

run_cmd do
  checkNativeProofAxioms ``sent
  checkNativeProofAxioms ``formatted
  checkNativeProofAxioms ``reported
  checkNativeProofAxioms ``header
  checkNativeProofAxioms ``amount
  checkNativeProofAxioms ``result
  checkNativeProofAxioms ``previous

end NativeProof.LocalCReply
