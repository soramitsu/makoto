import LocalBranch

/-!
Read the control inputs from the same search frame and header as the
descriptor samples. Indexing by the transfer row includes searches that
had no transfers. A present reply is distinguished from a nonempty one.
-/
namespace NativeProof.LocalSelection
open LocalFlags (Flags flags read)
open LocalControl (Guards)
open LocalBranch (denied guards execute)
open LocalPorts (Samples value)
open PlainTrace (Frame)
open HeaderTrace (Capture)
open PayloadReplay (recorded)

theorem replies :
    flags.map (fun x => (denied x, x.hit)) =
      recorded.calls.map (fun r => (r.error,r.previous.isSome)) := by
  decide +kernel

theorem reply {n : Nat} {x : Flags} (here : flags[n]? = some x) :
    ∃ r, recorded.calls[n]? = some r ∧ denied x = r.error ∧ x.hit = r.previous.isSome := by
  have same := congrArg (fun xs => xs[n]?) replies.symm
  simp only [List.getElem?_map, here, Option.map_some, Option.map_eq_some_iff] at same
  obtain ⟨r, atCall, eq⟩ := same
  exact ⟨r, atCall, congrArg Prod.fst eq.symm, congrArg Prod.snd eq.symm⟩

def Verified (fs : List Frame) (cs : List Capture) (ts : TransferOrigin.Stream)
    (ls : List Samples) (gs : List Guards) : Prop :=
  gs.length = 35 ∧ ts.length = 35 ∧ ∀ n : Nat, n < 35 →
    ∃ ops i f c xs, ∃ r : PayloadReplay.Call, ∃ out : LocalControl.Output,
      ts[n]? = some ops ∧ TableReplay.inputs[n]? = some i ∧ fs[n]? = some f ∧ cs[n]? = some c ∧
      ls[n]? = some xs ∧ recorded.calls[n]? = some r ∧
      (read i f c).bind execute = some out ∧ gs[n]? = some out.guards ∧
      out.error = r.error ∧ out.previous = r.previous.isSome ∧
      LocalCode.run (value xs ops) [] out.path = some (xs.map LocalAssign.observed)

theorem verify {calls : ArenaTrace.Groups} {fs : List Frame} {cs : List Capture}
    {ts : TransferOrigin.Stream} {ls : List Samples} {gs : List Guards}
    (inputs : LocalFlags.Verified fs cs) (samples : LocalTrace.Verified calls fs ts ls)
    (total : ts.length = 35) (seen : gs = LocalBranch.log) : Verified fs cs ts ls gs := by
  subst gs
  refine ⟨LocalBranch.coverage.1, total, ?_⟩
  intro n lt
  have inside : n < ts.length := by rwa [total]
  let ops := ts[n]
  have atData : ts[n]? = some ops := List.getElem?_eq_getElem inside
  obtain ⟨row, _, f, xs, _, atRow, _, atFrame, atLocals, _, reached⟩ := samples n ops atData
  obtain ⟨x, atFlags, kind, valid⟩ := LocalFlags.agreement atRow
  obtain ⟨i, frame, c, atInput, shared, atHeader, got⟩ := inputs n x atFlags
  have equal := Option.some.inj (shared.symm.trans atFrame)
  subst frame
  obtain ⟨r, atReply, err, present⟩ := reply atFlags
  obtain ⟨out, ran, trace, prev, status, _, words⟩ :=
    LocalBranch.select row x (value xs ops) valid kind
  refine ⟨ops, i, f, c, xs, r, out, atData, atInput, atFrame, atHeader, atLocals, atReply, ?_, ?_,
    status.trans err, prev.trans present, words.trans (congrArg some (LocalAssign.points reached).symm)⟩
  · rw [got, Option.bind_some, ran]
  · rw [LocalBranch.log, List.getElem?_map, atFlags, Option.map_some, trace]

run_cmd do
  checkNativeProofAxioms ``replies
  checkNativeProofAxioms ``reply
  checkNativeProofAxioms ``verify

end NativeProof.LocalSelection
