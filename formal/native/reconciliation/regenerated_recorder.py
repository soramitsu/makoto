"""Tokenize the exact recorder and both generated branch-type declarations."""
import json
from hashlib import sha256
from pathlib import Path
import re

if __package__:
    from . import regenerated_census as census
else:
    import regenerated_census as census

HEADER = Path(__file__).with_name("regenerated_run.h")


def tokens(raw):
    return [x.decode("ascii") for x in census.lex(raw)]


def recorder(header):
    pattern = rb"^static void observe_cut\(void\) \{\n.*?^\}"
    body, = re.findall(pattern, header, re.M | re.S)
    census.check(len(re.findall(rb"\bobserve_cut\s*\(", header)) == 2, "extra recorder call")
    census.check(header.count(b"fputc(") == 1, "extra output")
    return dict(header=sha256(header).hexdigest(), body=tokens(body))


def extract(old, current):
    def decl(model):
        row, = re.findall(rb"^enum zBranchType \{ [^{}\n]+ \};", model, re.M)
        return tokens(row)
    return dict(old=decl(old), current=decl(current), **recorder(HEADER.read_bytes()))


def witness(data):
    census.check(data == dict(old=data["old"], current=data["current"],
                              **recorder(HEADER.read_bytes())), "unrelated recorder")
    def literal(words):
        census.check(all(w.isascii() and w.isprintable() for w in words), "non-ascii token")
        return json.dumps(words)
    return """import BranchRecorder

namespace NiuePay.RecorderReadback
open BranchRecorder BranchWire
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def earlier : List String := """+literal(data["old"])+"""
def current : List String := """+literal(data["current"])+"""
def program : List String := """+literal(data["body"])+"""

theorem older : read earlier program = some format := by decide +kernel
theorem newer : read current program = some format := by decide +kernel

theorem shift :
    read current (program.map fun t => if t = "5" then "4" else t) = none :=
  by decide +kernel

theorem swap :
    read current (program.map fun t => if t = "2" then "3" else t) = none :=
  by decide +kernel

theorem missing : read current program.dropLast = none := by decide +kernel

theorem records {a b : BranchHelper.Model} (paired : BranchTransfer.Matches a b) :
    ∃ rows : List Sample, rows.length = 20069980 ∧
      rows.head? = some (Trajectory.start.1.pc,11) ∧
      rows.getLast? = some (0x340000000,10) ∧
      ∀ extra l d raw, let s := Trajectory.Flat.boot extra
        let initial := BranchHelper.opened s.pc .reset false
        ((∃ hs writes, observe a .sail l d 20069979 s initial = some hs ∧
           save format hs writes = some raw) ↔ raw = rows) ∧
        ((∃ hs writes, observe b .generated l d 20069979 s initial = some hs ∧
           save format hs writes = some raw) ↔ raw = rows) := by
  obtain ⟨rows,len,first,last,checks⟩ := retail paired
  refine ⟨rows,len,first,last,?_⟩
  intro extra l d raw
  simp only [monitored newer]
  exact checks extra l d raw

#print axioms older
#print axioms newer
#print axioms shift
#print axioms swap
#print axioms missing
#print axioms records
end NiuePay.RecorderReadback
"""
