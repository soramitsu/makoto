import FrameRawPackage

/-! The checked release fixes both identity widths independently of
    any particular certificate decoder. A direct receipt reconstructed
    from these fields and an external weight list has a unique reading. -/

namespace Makoto.S1.ScalarHost.Intake
open NativeProof RuntimeRefinement HostMatrixSource EvidenceReplay EvidenceSource
open Bridge CoreVC CoreVC.Native CoreVC.Native.Published Windows
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

private theorem countPairs {cs : List Char} {bs : Bytes}
    (read : EvidenceRead.hexPairs cs = some bs) : cs.length = 2 * bs.length := by
  induction cs using EvidenceRead.hexPairs.induct generalizing bs with
  | case1 => cases read; rfl
  | case2 a b tail ih =>
    simp only [EvidenceRead.hexPairs,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at read
    obtain ⟨_,_,_,_,rest,more,rfl⟩ := read
    simp [ih more]
    omega
  | case3 => cases read

private theorem digestWidth {j : CoreJson.J} {key : String} {b : Bytes}
    (seen : Published.digest j key = some b) : b.length = 32 := by
  simp only [Published.digest,EvidenceRead.digest,Option.bind_eq_bind,Option.bind_eq_some_iff] at seen
  obtain ⟨_,_,s,_,_,good,read⟩ := seen
  have width : s.length = 71 := by simp [guard] at good; exact good.2
  have size := countPairs read
  rw [List.length_drop,String.length_toList,width] at size
  omega

private theorem rowWidth {j : CoreJson.J} {r : Published.Row}
    (seen : decodeRow j = some r) : r.goal.length = 32 := by
  simp only [decodeRow,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at seen
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,goal,rfl⟩ := seen
  exact digestWidth goal

private theorem receiptWidths {js : List CoreJson.J} {rows : List Published.Row}
    {files : Files} {rs : List Receipt}
    (decoded : js.mapM decodeRow = some rows) (linked : attach files rows = some rs) :
    ∀ r ∈ rs, r.digest.length = 32 := by
  induction js generalizing rows rs with
  | nil =>
    cases Option.some.inj decoded
    cases Option.some.inj linked
    simp
  | cons j js ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at decoded
    obtain ⟨row,first,tail,rest,rfl⟩ := decoded
    simp only [attach,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at linked
    obtain ⟨_,_,_,more,rfl⟩ := linked
    intro r mem
    rcases List.mem_cons.mp mem with rfl | next
    · exact rowWidth first
    exact ih rest more _ next

theorem widths {route : Route} {prelude : Bytes} {x : Package} {packet : ScalarHost.Packet}
    (ok : ScalarHost.inspect route prelude x = some packet) :
    packet.base.length = 32 ∧ ∀ r ∈ packet.receipts, r.digest.length = 32 := by
  simp only [ScalarHost.inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,_,h,header,_,_,_,_,_,_,_,_,_,linked,_,_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := ok
  simp only [Published.decode,Option.bind_eq_bind,Option.bind_eq_some_iff] at header
  obtain ⟨_,_,_,rows,_,_,_,base,done⟩ := header
  split at done
  · cases done
    exact ⟨digestWidth base,receiptWidths rows linked⟩
  contradiction

def candidate (e : Expected) (weights : List Weights) : Cert :=
  ⟨e,.direct,[],[],[],weights,false⟩

theorem recovered {base bytes : Bytes} {g : Goal} {r : Receipt} {weights : List Weights}
    (baseWidth : base.length = 32) (goalWidth : r.digest.length = 32)
    (encoded : EvidenceWire.canonical (candidate (r.expected base g) weights) = some bytes) :
    original bytes = some (candidate (r.expected base g) weights) := by
  have read := EvidenceRoundtrip.read_canonical _ _ baseWidth goalWidth encoded
  simp only [original,read,Option.bind_eq_bind,Option.bind_some]
  have sel : EvidencePreparation.select profile4 profile4 false = some .original := by decide
  simp [candidate,Receipt.expected,guard,sel]

run_cmd do
  checkNativeProofAxioms ``widths
  checkNativeProofAxioms ``recovered

end Makoto.S1.ScalarHost.Intake
