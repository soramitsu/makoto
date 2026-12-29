import ControlBounds
import Utf8Complete
import Crc16Progress
import Lean
import FormatCases0
import FormatCases1
import FormatCases2
import FormatCases3
namespace FormatProgress
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option linter.unusedVariables false
@walk@
def start := @start@
def raw : Array Nat := #@raw@
def env : Norito.Native.Flow.Env := ⟨#[@crc@,@utf@],#[@memcpy@],#[],#[]⟩
def UTFDone (length : Nat) := ∀ choices clobbers bytes, ∃ pc dt ret,
  Norito.Release.Utf8Progress.entry 0 length length = some pc ∧
  Norito.Release.Utf8Progress.Run Norito.Release.Utf8Progress.decodedTable Norito.Release.Utf8Progress.nativeCost
    84 choices clobbers bytes pc (Norito.Release.Utf8Progress.entryCount 0 length length) dt ret ∧
    19+dt ≤ 88*length+404
theorem utfReturns (n : BitVec 64) : UTFDone n.toNat := by
  intro sel clobbers bytes; simpa only [Nat.sub_zero] using Norito.Release.Utf8Progress.validatorTerminates
    0 n.toNat n.toNat ⟨by decide,n.isLt,n.isLt⟩ sel clobbers bytes
def prefixReturns (n cap : BitVec 64) := ∃ (h : n.toNat ≤ cap.toNat), ∀ a b,
  ofProof (Norito.Release.Crc16.prefixReturns cap.toNat n.toNat a b h cap.isLt)
theorem crcReturns (n cap : BitVec 64) (h : n ≤ cap) : prefixReturns n cap :=
  ⟨h, fun a b => Norito.Release.Crc16.prefixReturns cap.toNat n.toNat a b h cap.isLt⟩
def Child (cap tagLen bodyLen : BitVec 64) (atPC : Nat × Nat) : Prop :=
  if atPC = (@tag_call@,@utf@) then UTFDone tagLen.toNat else
  if atPC = (@body_call@,@utf@) then UTFDone bodyLen.toNat else
  if atPC = (@crc_call@,@crc@) then prefixReturns (tagLen+1+bodyLen) cap else False
@routes@def Ready {α} (a b c d : α) (first second : Bool) :=
  if second then (if first then d else c) else if first then b else a
theorem helperReturns @binders@ (tagCached bodyCached : Bool) (ok : FormatCases0.valid @args@ = true) :
    Ready (R0.Done @args@) (R1.Done @args@) (R2.Done @args@) (R3.Done @args@) tagCached bodyCached := by
  cases tagCached <;> cases bodyCached
  exact R0.returns @args@ ok
  exact R2.returns @args@ ok
  exact R1.returns @args@ ok
  exact R3.returns @args@ ok
def publicRaw : Array Nat := #@public@
theorem wrapperEntry : wrap @pub@ publicRaw = some (start, false, false) := by decide +kernel
theorem publicReturns @binders@ (ok : FormatCases0.valid @args@ = true) :
    wrap @pub@ publicRaw = some (start,false,false) ∧ R0.Done @args@ := ⟨wrapperEntry, R0.returns @args@ ok⟩
theorem reachedLoopRejected : walk env start (raw.set! @index@ 0x14000000) @count@ start FormatCases0.fixed@case@ = none := by decide +kernel
end FormatProgress
open Lean in
run_cmd do
  let allowed := #[`propext,`Quot.sound,`Classical.choice]
  FormatCases0.Audit.checkCoreAxioms ``FormatCases0.partition false
  FormatCases1.Audit.checkCoreAxioms ``FormatCases1.partition false
  FormatCases2.Audit.checkCoreAxioms ``FormatCases2.partition false
  FormatCases3.Audit.checkCoreAxioms ``FormatCases3.partition false
  for n in [``FormatProgress.helperReturns,``FormatProgress.publicReturns,``FormatProgress.reachedLoopRejected] do
    for ax in ← collectAxioms n do unless allowed.contains ax do throwError "unexpected axiom {ax}"
#print axioms FormatProgress.helperReturns
