import ControlBounds
import CompressorSha2
open Norito.Release.Bounds
open Norito.Native.Flow
namespace FinalizeProgress
set_option maxRecDepth 16000
set_option maxHeartbeats 0
@0@
def env : Env := ⟨#[@1@],#[@2@],#[@3@],#[@4@]⟩
def raw : Array Nat := #[@5@]
def atPC (pc : Nat) : Option Transfer := do
  guard (@6@ ≤ pc && pc < @7@ && (pc-@6@)%4 == 0)
  let w ← raw[(pc-@6@)/4]?
  decode env false @6@ @7@ pc w
abbrev Done := Finishes atPC @1@ @8@ CompressorSha2.machine
@9@theorem finalizeFinishes : Done @6@ @10@ := at@6@
example : (decode env false @6@ @7@ @11@ 0x94000000) = none := by decide +kernel
end FinalizeProgress
