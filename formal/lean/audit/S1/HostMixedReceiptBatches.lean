import HostMixedReceiptAliases

/-! The number of batches can exceed five. An early round may
    expose fewer than eight facts. Keep the final round within
    the forty-premise limit and retain the original hypothesis order. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

open Ukehi

namespace Receipts.Focus
open NativeProof EvidenceReplay


def batches (rows : List Fact) : Nat → Names → List Nat → List Nat
  | 0,_,kept => kept
  | n+1,known,kept =>
    if kept.length ≥ 40 then kept else
    let cand := (rows.filter fun f => !kept.contains f.index).filterMap (score known)
    let chosen := ((cand.mergeSort before).take (min 8 (40 - kept.length))).map Score.row
    if chosen.isEmpty then kept
    else batches rows n (known ++ chosen.flatMap Fact.vars).eraseDups (kept ++ chosen.map Fact.index)

def complete (g : Obligation) : Obligation :=
  if g.hyps.length ≤ 128 then g else
    let chosen := batches (g.hyps.zipIdx.map (fact g.claim)) 40 g.claim.free.eraseDups []
    {g with hyps := Raw.Full.Goal.Cert.kept chosen.contains g.hyps}

theorem original [Meaning] {p : Schema.Program} {g : Obligation}
    (h : (complete g).Valid p) : g.Valid p := by
  unfold complete at h
  split at h
  · exact h
  intro ρ bound hyps
  apply h ρ bound
  intro t mem
  obtain ⟨x,kept,rfl⟩ := List.mem_map.mp mem
  have found := List.mk_mem_zipIdx_iff_getElem?.mp (List.mem_filter.mp kept).1
  exact hyps _ (List.mem_iff_getElem?.mpr ⟨_,found⟩)

end Receipts.Focus

#print axioms Receipts.Focus.original
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
