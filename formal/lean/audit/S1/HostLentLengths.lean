import HostLoanReturn
import HostMutableEnter

/-! Reuse the actual write relation to carry every borrowed argument
    through a two-instruction host wrapper. The return destination for
    the status is disjoint from the parameters. -/
namespace Makoto.S1.HostLive.StaticFlow.Sequence.Lent
open Schema Raw Full Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

variable {p : Schema.Program} {entry f g : Func} {b : Raw.Budget}
  {c : Raw.Config Window} {s out : Store} {vs : List Full.Value}
  {h : Wrapper.Head} {a : Site} {t : Host.State} {rows : List Obligation}
  {i j n d H : Nat} {obs : Machine.Obs} {input : Calls.Oracle} {w u : Effects.World}
  {I : Continue Window} {Q : Machine.Goal Window}
  {root : Origin} {slots : List Nat}

private theorem original {k : Nat} {v : Full.Value}
    (prep : Calls.prepare p g vs = some s)
    (atSlot : vs[k]? = some v) : s.locals[k]? = some v := by
  have lt := (List.getElem?_eq_some_iff.mp atSlot).choose
  rw [(Calls.prepared prep).1]
  exact (List.getElem?_append_left lt).trans atSlot

theorem preserved [Meaning] (prep : Calls.prepare p g vs = some s)
    (away : g.params.length ≤ a.dst)
    (write : Written s a.dst a.slot a.old t out)
    (typed : Full.typed p g out = true) :
    Goal.Complete p g out ∧ Goal.Spans p g vs out := by
  obtain ⟨_,count,_,live,_⟩ := Calls.prepared prep
  have kept : Goal.Kept g out := by
    intro k ex
    obtain ⟨_,at',_⟩ := (Option.any_eq_true ..).mp ex
    have low : k < vs.length := count.symm ▸ (List.getElem?_eq_some_iff.mp at').choose
    have neq : k ≠ a.dst := by omega
    by_cases yes : a.slot = some k
    · simp [Goal.slot,write.buffer k yes,write.bufferLive]
    have seen := original prep (List.getElem?_eq_getElem low)
    simpa only [Goal.slot,write.other k neq yes,seen,Option.getD_some] using live _ (List.getElem_mem low)
  refine ⟨kept.complete typed .refl,?_⟩
  intro k v decl _ inputAt _ _
  have low := (List.getElem?_eq_some_iff.mp inputAt).choose
  have old := original prep inputAt
  by_cases yes : a.slot = some k
  · rw [(write.prior k yes).1] at old
    cases old
    simp [Goal.slot,write.buffer k yes,encode,Value.children,write.bufferLength]
  · have neq : k ≠ a.dst := by omega
    simp [Goal.slot,write.other k neq yes,old]

#print axioms preserved
end Makoto.S1.HostLive.StaticFlow.Sequence.Lent
