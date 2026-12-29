import HostMixedReceiptRemainder
import Lean.Data.Json

open Makoto.S1
open Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open NativeProof EvidenceReplay

/-! Exercise the independent path on matching published Windows Ofuda.
    The caller supplies one directory per package in the same build, each
    containing ofuda and ordinally named certificates. The matching build
    must still verify the archive and its signed release separately. -/

open Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows

private def checkSelection : IO Unit := do
  let xs : List Raw.Full.Goal.Var := [⟨0,.Slice .MathInt,.result⟩,⟨1,.Slice .MathInt,.result⟩]
  let eq : Raw.Full.Goal.Term := .bin .eq (.var (.free 0 (.Slice .MathInt)))
      (.var (.free 1 (.Slice .MathInt)))
  let some h := Receipts.Lengths.choosePremise xs eq | throw (IO.userError "length consequence")
  unless (Receipts.Lengths.usable xs eq).isNone &&
      (Receipts.Lengths.choosePremise xs (.not eq)).isNone &&
      (Receipts.Lengths.choosePremise xs (.bin .imp (.prop true) eq)).isNone &&
      (Receipts.Lengths.choosePremise xs (.bin .or (.prop false) eq)).isNone &&
      (Raw.Full.Goal.Cert.formula (xs.zipIdx.map Receipts.Lengths.shift) id 32 h).isSome do
    throw (IO.userError "changed polarity or unsupported length claim")

open Receipts.Sequences in
private def checkSequences : IO Unit := do
  let lit : Raw.Full.Goal.Term := .node (.Slice .MathInt) .list (.cons (.int 7) (.cons (.int 8) .nil))
  let var : Raw.Full.Goal.Term := .var (.free 3 (.Slice .MathInt))
  let other : Raw.Full.Goal.Term := .fill 2 (.int 5)
  let eq : Raw.Full.Goal.Term := .bin .eq var lit
  unless measure lit = .int 2 ∧ measure other = .int 2 ∧
      measure (.set false lit (.int (-1)) (.int 0)) = .int 2 ∧
      measure (.set true lit (.int 2) (.int 0)) = .int 2 ∧
      measure (.set false var (.int 0) (.int 0)) = .len var ∧
      premise eq = .bin .eq (.len var) (.int 2) ∧
      simplify eq = eq ∧ premise (.not eq) = .not eq ∧
      premise (.bin .imp (.prop true) eq) = .bin .imp (.prop true) eq ∧
      simplify (.bin .eq lit other) = .bin .eq lit other do
    throw (IO.userError "sequence polarity or length")

open Makoto.S1.Raw.Full.Goal Receipts.Consequences in
private def checkLogic : IO Unit := do
  let q : Term := .var (.bound 3)
  let bound (j : Nat) (n : Int) (body : Term) : Term :=
    .all 3 .MathInt (.bin .imp (.bin .le (.int 0) q)
      (.bin .imp (.bin .lt (.var (.bound j)) (.int n)) body))
  let body : Term := .bin .lt q (.int 3)
  let lit : Term := .node (.Slice .MathInt) .list (.cons (.int 8) .nil)
  let value : Term := .node (.Option .MathInt) .some (.cons (.int 2) .nil)
  let probe (i : Int) : Term := .bin .eq (.get .MathInt lit (.int i)) (.int 8)
  let guard (j : Nat) (n : Int) : Term := .all 3 .MathInt (.bin .imp
    (.bin .eq value (.node (.Option .MathInt) .some (.cons (.var (.bound j)) .nil)))
    (.bin .lt q (.int n)))
  let arm (j : Nat) : Term := .pick (.Option .MathInt) (some 1) (some j) value body (.prop false)
  let premise : Term := .bin .eq q (.int 2)
  let s := extend blank premise
  unless close blank (bound 3 3 body) && !(close blank (bound 3 4 body)) &&
      !(close blank (bound 9 3 body)) && !(close s (bound 3 4 body)) &&
      !(close blank (bound 3 65 (.bin .lt q (.int 65)))) &&
      close blank (probe 0) && !(close blank (probe 1)) && !(close blank (.not (probe (-1)))) &&
      close blank (arm 3) && !(close blank (arm 4)) &&
      close blank (guard 3 3) && !(close blank (guard 3 2)) && !(close blank (guard 4 3)) &&
      close s body && !(close blank body) && !(close blank (.not body)) &&
      !(close (extend blank (.not premise)) body) &&
      !(close blank (.bin .imp (.prop true) (.prop false))) do
    throw (IO.userError "unjustified alias, payload, loop bound or polarity")

private def checkMutation (c : Cert) (g : Ukehi.Claim)
    (raw : Bytes) : IO Unit := do
  let changed := { c with weights := c.weights.map (·.map (fun _ => 0)) }
  let some altered := EvidenceWire.canonical changed | throw (IO.userError "changed wire")
  let some unhandled := EvidenceWire.canonical {c with translation := .expanded} |
    throw (IO.userError "changed selector")
  if Receipts.Consequences.replay unhandled g || Receipts.Consequences.replay altered g ||
      Receipts.Consequences.replay raw (.example (.prop false)) || altered == raw || (EvidenceRead.read altered).isNone || (EvidenceRead.read (raw ++ [10])).isSome ||
      Receipts.assess altered g || Receipts.Sequences.again altered g ||
      Receipts.assess raw (.example (.prop false)) then
    throw (IO.userError s!"accepted control for {c.id}")

private def readOfuda (dir : System.FilePath) : IO (String × Bytes) := do
  let file ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile (dir / "ofuda")))
  let some base := EvidenceRead.digest (← IO.ofExcept (file.getObjVal? "base")) |
    throw (IO.userError "invalid base")
  let profile ← IO.ofExcept (do (← (← file.getObjVal? "toolchain").getObjVal? "saniwa_profile").getStr?)
  return (profile,base)

def main (paths : List String) : IO Unit := do
  let inputs::receipts::packs := paths | throw (IO.userError "inputs receipts packages")
  checkSelection
  checkSequences
  checkLogic
  let mut total := 0
  let mut passed := 0
  let mut checked := 0
  for pack in packs do
    let obs := (← IO.FS.readBinFile (inputs ++ "/" ++ pack ++ ".ukehi")).data.toList
    let core := (← IO.FS.readBinFile (inputs ++ "/" ++ pack ++ ".json")).data.toList
    let some (d,_,_,ls) := Receipts.audit core obs | throw (IO.userError pack)
    let dir := System.FilePath.mk receipts / pack
    let (profile,base) ← readOfuda dir
    let mut rows := []
    for i in [:d.goals.length] do
      rows := (← IO.FS.readBinFile (dir / s!"{i}.cert")).data.toList :: rows
    rows := rows.reverse
    let some cs := Receipts.receive d profile base rows | throw (IO.userError (pack ++ " mismatch"))
    if cs.length != d.goals.length || (Receipts.receive d profile base rows.reverse).isSome ||
        (Receipts.receive d profile base rows.tail).isSome ||
        (Receipts.receive d profile [] rows).isSome ||
        (Receipts.receive d "" base rows).isSome then throw (IO.userError (pack ++ " controls"))
    let mut ids := []
    let mut considered := 0
    for (c,i) in cs.zipIdx do
      let possible := decide (c.translation = .direct) || Receipts.Consequences.allowed c.translation
      if possible then considered := considered + 1
      if Receipts.singleton.accepts rows ls i then
        unless possible do throw (IO.userError s!"unexpected selector {c.id}")
        let some raw := rows[i]? | throw (IO.userError "missing evidence")
        let some (k,g) := ls[i]? | throw (IO.userError "missing statement")
        unless k.id == c.id do throw (IO.userError "mismatched goal")
        checkMutation c g raw
        ids := c.id :: ids
        IO.println s!"accepted {pack} {i} {c.id}"
        (← IO.getStdout).flush
    total := total + cs.length
    passed := passed + ids.length
    checked := checked + considered
    IO.println s!"total {pack} {ids.length} of {considered} among {cs.length}"
    (← IO.getStdout).flush
  IO.println s!"Replayed {passed} of {checked} direct, bounds, congruence or contextual receipts among {total} canonical receipts. Rejected zero weights and false conclusions for each success."
