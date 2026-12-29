import FrameReceiptUnique

/-! For any interpreter call relation, the original host release
    predicate is equivalent to the input comparison and successful
    returns on just the submitted words. This direction reconstructs
    the trace from accepting observations, including every omitted
    zero in the original certificate weights. -/

namespace Makoto.S1.ScalarHost.Intake
open NativeProof RuntimeRefinement HostMatrixSource EvidenceReplay EvidenceSource
open Bridge CoreVC CoreVC.Native CoreVC.Native.Published Windows
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

open Execution

def Returned (host : RuntimeRefinement.Calls) (i : Invocation) : Prop :=
  host i.cells i.weights i.columns (.ok (.returned (.bool true)))

def Observed (host : RuntimeRefinement.Calls) (os : List Record) : Prop :=
  ∀ i ∈ os.flatMap Record.calls, Returned host i

variable {host : RuntimeRefinement.Calls} {m : EvidenceReplay.Matrix} {w : Weights}
    {ms : List EvidenceReplay.Matrix} {ws : List Weights} {suggest : Suggest} {base : Bytes}
    {g : Goal} {r : Receipt} {gs : List Goal} {rs : List Receipt}

private theorem dispatch (ok : Host host m w (.ok true)) :
    ∃ i, issued (m,w) = Invocation.dispatch i ∧ Returned host i := by
  cases sent : build m w with
  | reject | limit => simp [Host,sent] at ok
  | invoke c v n =>
    simp only [Host,sent] at ok
    obtain ⟨out,called,response⟩ := ok
    cases (accepting out).mp response.symm
    exact ⟨⟨c,v,n⟩,sent,called⟩

theorem batch (ok : Batch host ms ws) :
    ∃ is : List Invocation, (ms.zip ws).map issued = is.map Invocation.dispatch ∧ ∀ i ∈ is, Returned host i := by
  induction ok with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons yes _ ih =>
    obtain ⟨i,first,called⟩ := dispatch yes
    obtain ⟨is,rest,others⟩ := ih
    refine ⟨i::is,by simp [first,rest],?_⟩
    intro j mem
    rcases List.mem_cons.mp mem with rfl | h
    · exact called
    exact others j h

private theorem restored {c : Cert} (read : CoreVC.Native.original r.bytes = some c)
    (identity : c.toExpected = r.expected base g) (selector : c.translation = .direct)
    (cuts : c.cuts = []) (steps : c.steps = []) (parts : c.parts = []) :
    candidate (r.expected base g) c.weights = c := by
  simp only [CoreVC.Native.original,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at read
  obtain ⟨other,_,_,plain,eq⟩ := read
  subst other
  have profileEq : c.profile = profile4 := congrArg Expected.profile identity
  have flag : c.prepared = false := by
    cases h : c.prepared with
    | false => rfl
    | true =>
      have invalid : EvidencePreparation.select profile4 profile4 true ≠ some .original := by decide
      simp [guard,profileEq,h,invalid] at plain
  cases c
  cases identity
  cases selector
  cases cuts
  cases steps
  cases parts
  cases flag
  rfl

theorem observation (yes : Item suggest host base g r) :
    ∃ o, check suggest base g r o = some () ∧ ∀ i ∈ o.calls, Returned host i := by
  obtain ⟨p,x,proposed,compiled,ok⟩ := yes
  obtain ⟨c,width,rows,ms,read,identity,encoded,selector,cuts,steps,parts,
    ready,packed,nonempty,batchOk⟩ := received (compared ok)
  obtain ⟨calls,sent,seen⟩ := batch batchOk
  have restoredCert := restored read identity selector cuts steps parts
  have generated : regen direct (prepared x) c = some ms := by
    simp [regen,direct,guard,EvidenceSource.kind,selector,cuts,steps,parts,ready,packed]
  refine ⟨⟨g.id,c.weights,calls⟩,?_,seen⟩
  simp [check,guard,proposed,compiled,restoredCert,encoded,generated,nonempty,aligned batchOk,sent]

theorem reconstruct (yes : Each (Item suggest host base) gs rs) :
    ∃ os, compareAll suggest base gs rs os = some () ∧ Observed host os := by
  induction yes with
  | nil => exact ⟨[],rfl,by simp [Observed]⟩
  | cons first _ ih =>
    obtain ⟨o,one,calls⟩ := observation first
    obtain ⟨os,more,others⟩ := ih
    refine ⟨o::os,by simp [compareAll,one,more],?_⟩
    intro i mem
    rw [List.flatMap_cons] at mem
    exact (List.mem_append.mp mem).elim (calls i) (others i)

variable {route : Route} {prelude : Bytes} {x : Package}

theorem hostRelease : Released route host prelude x ↔
    ∃ os, compare route prelude x os = some () ∧ Observed host os := by
  constructor
  · rintro ⟨packet,inspected,accepted⟩
    obtain ⟨os,checked,seen⟩ := reconstruct accepted
    exact ⟨os,by simp [compare,inspected,checked],seen⟩
  · rintro ⟨os,ok,calls⟩
    obtain ⟨qs,generated,issuedAll⟩ := complete ok
    refine Execution.release.mpr ⟨qs,generated,?_⟩
    intro q member
    have dispatched : issued q ∈ arguments os := issuedAll ▸ List.mem_map_of_mem member
    obtain ⟨i,called,eq⟩ := List.mem_map.mp dispatched
    have sent : build q.1 q.2 = .invoke i.cells i.weights i.columns := eq.symm
    rw [Host,sent]
    exact ⟨_,calls i called,rfl⟩

theorem observedHost {os : List Record} (ok : compare route prelude x os = some ()) :
    Released route host prelude x ↔ Observed host os := by
  constructor
  · intro yes
    obtain ⟨other,checked,seen⟩ := hostRelease.mp yes
    cases exactInput checked ok
    exact seen
  · intro yes
    exact hostRelease.mpr ⟨os,ok,yes⟩

run_cmd do
  checkNativeProofAxioms ``batch
  checkNativeProofAxioms ``observation
  checkNativeProofAxioms ``reconstruct
  checkNativeProofAxioms ``hostRelease
  checkNativeProofAxioms ``observedHost

end Makoto.S1.ScalarHost.Intake
