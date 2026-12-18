"""Submit the two complete observer logs to Lean in the same disposable project."""
from retry_c import require


def numerals(raw):
    # Keep every input byte. The sentinel above the last byte makes the
    # encoding injective, including when the last byte is zero.
    lines = raw.splitlines(keepends=True)
    require(b"".join(lines) == raw, "lost observer bytes")
    packed = [int.from_bytes(line + b"\x01", "little") for line in lines]
    return "[\n    " + ",\n    ".join(map(hex, packed)) + "]"


def source(name, record):
    shared, lookup = record["wire"]
    return f"""import LocalCapture
import LocalWireReader
namespace NativeProof.PlainCapture.{name}
open LocalWireLookup (check paired complete)
open LocalWireReader (schema decode)

def sharedBytes : List Nat := {numerals(shared)}
def lookupBytes : List Nat := {numerals(lookup)}

def sharedLog := LocalWireTransfer.transfer headers locals transfers releases
def lookupLog := LocalWireLookup.lookup frames locals

theorem sharedChecked : check sharedBytes complete sharedLog = true := by decide +kernel
theorem lookupChecked : check lookupBytes paired lookupLog = true := by decide +kernel

theorem decoded :
    ∃ ms rs, sharedLog = some ms ∧ lookupLog = some rs ∧
      decode (schema ms) (LocalWire.bytes sharedBytes) = some ms ∧
      decode (schema rs) (LocalWire.bytes lookupBytes) = some rs ∧
      ms.length = 1523 ∧ rs.length = 379 ∧
      (ms.filterMap LocalWireLookup.fromShared).map some = rs.map LocalWireLookup.marker := by
  obtain ⟨ms, h, all, first⟩ := LocalWireReader.recover sharedChecked
  obtain ⟨rs, k, matching, second⟩ := LocalWireReader.recover lookupChecked
  exact ⟨ms,rs,h,k,first,second,LocalWireLookup.joined all matching⟩

run_cmd do
  checkNativeProofAxioms ``sharedChecked
  checkNativeProofAxioms ``lookupChecked
  checkNativeProofAxioms ``decoded

end NativeProof.PlainCapture.{name}
"""


def sources(records):
    for name in ("System", "Reuse", "Fresh"):
        yield name+"Wire", source(name, records[name])


def decoding():
    # The reader receives the channel and bytes only. It infers the field
    # kinds, including the different meanings of B and E in the two files.
    names = ("System", "Reuse", "Fresh")
    imports = "".join(f"import {name}Wire\n" for name in names)
    proofs = "".join(f"""
namespace {name}

theorem recovered :
    LocalWireJoined.Verified sharedBytes lookupBytes sharedLog lookupLog :=
  LocalWireJoined.verify (hs := headers) (xs := locals) (ts := transfers)
    (fs := releases) (frames := frames) decoded

run_cmd checkNativeProofAxioms ``recovered

end {name}
""" for name in names)
    return (imports + "import LocalWireJoined\nnamespace NativeProof.PlainCapture\n" +
            proofs + "end NativeProof.PlainCapture\n")
