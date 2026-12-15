"""Check table ownership with allocation addresses in one shared arena."""
import argparse
import json
import os
from pathlib import Path
import tempfile

import arena_capture
from get_allocation import require
from linked_goals import prove_module
import plain_audit
import provenance_capture

HERE = Path(__file__).resolve().parent
MODULES = ("Arena", "ArenaBytes", "ArenaLifetime", "ArenaSnapshot", "ArenaPlan",
           "ArenaTrace", "ArenaRelocate", "ArenaRecord", "ArenaGenerate", "ArenaObserved", "ArenaFields",
           "ProvenanceOwners", "ProvenanceGrowth", "ProvenanceOrder", "ProvenanceBalance",
           "ProvenanceBook", "ProvenanceSlab", "ProvenancePlan", "ProvenanceFresh",
           "ProvenanceHistory", "ProvenanceBinding", "ProvenanceObserved", "ProvenanceReads",
           "PlainEdit", "PlainLayout", "PlainMove", "PlainPreserve", "PlainPool", "PlainHistory",
           "PlainPlan", "PlainTrace", "PlainAccess", "PlainUses", "PlainFresh", "PlainSchedule", "PlainReplay")


def events(group):
    encoded = []
    for tag, serial, address, size in group:
        kind = {"A": "grant", "F": "free"}[tag]
        encoded.append(f".{kind} ⟨{serial}, {address}, {size}⟩")
    return "[" + ", ".join(encoded) + "]"


def groups(rows):
    return "[\n    " + ",\n    ".join(map(events, rows)) + "]"


def render(portable):
    template = (HERE / "ArenaRecord.lean.inc").read_text(encoding="utf-8")
    require(template.count("@calls@") == template.count("@cleanup@") == 1, "review arena markers")
    return template.replace("@calls@", groups(portable["calls"])).replace("@cleanup@", groups(portable["cleanup"]))


def sources(work):
    portable = json.loads((work / "arena.json").read_bytes())
    arena_capture.validate(work, portable)
    for name in MODULES:
        if name == "ArenaRecord":
            yield name, render(portable)
        elif name == "ProvenanceReads":
            template = (HERE / f"{name}.lean.inc").read_text(encoding="utf-8")
            require(template.count("@reads@") == 1, "review provenance read marker")
            reads = list(provenance_capture.key_reads(*arena_capture.inputs(work)))
            yield name, template.replace("@reads@", repr(reads))
        else:
            yield name, (HERE / f"{name}.lean.inc").read_text(encoding="utf-8")


def encode(portable):
    return (json.dumps(portable, separators=(",", ":")) + "\n").encode("ascii")


def cells(fields):
    # Preserve the complete object representation. Lean recovers each of
    # the three words, including the address used to follow the descriptor.
    def encode_cell(cell):
        address, raw = cell
        require(len(raw) == 48, "wrong descriptor width")
        return f"({address}, {int.from_bytes(bytes.fromhex(raw), 'little')})"

    return "[" + ", ".join(map(encode_cell, fields)) + "]"


def raw_proof(record, label):
    # These declarations contain actual pointers and stay in a temporary
    # project. Both allocators are checked before any address translation.
    calls = groups(record["calls"])
    stop, = record["cleanup"]
    rows = record["fields"]
    captured = ",\n    ".join(map(cells, rows))
    # Keep the key cell at its correct offset and substitute the value's
    # equally long descriptor. Only the payload pointer changes.
    wrong = rows[4].copy()
    wrong[2] = [wrong[2][0], wrong[3][1]]
    return f"""namespace {label}

def calls : ArenaTrace.Groups := {calls}

def cleanup : List Arena.Event := {events(stop)}

def samples : List (List ArenaFields.Sample) := [
    {captured}]

theorem accepted : ArenaTrace.full calls cleanup := by
  unfold ArenaTrace.full
  decide +kernel

theorem ownership :
    ArenaBytes.allowed ArenaBytes.blank (calls.flatten ++ cleanup) ∧
    (calls.flatten ++ cleanup).foldl ArenaBytes.applyEvent ArenaBytes.blank = ArenaBytes.blank :=
  ArenaTrace.full_bytes accepted

theorem descriptors :
    ArenaFields.check Arena.empty calls ArenaFields.expected samples = true := by decide +kernel

theorem exchanged :
    ArenaFields.check Arena.empty (calls.take 5) (ArenaFields.expected.take 5)
      (samples.take 4 ++ [{cells(wrong)}]) = false := by decide +kernel

run_cmd do
  checkNativeProofAxioms ``accepted
  checkNativeProofAxioms ``ownership
  checkNativeProofAxioms ``descriptors
  checkNativeProofAxioms ``exchanged

end {label}
"""


def check_raw(work, env, system, slab, sanitize):
    body = ("import ArenaFields\nnamespace NativeProof.ArenaCapture\n" +
            raw_proof(system, "System") + raw_proof(slab, "Slab") + "end NativeProof.ArenaCapture\n")
    with tempfile.TemporaryDirectory(prefix="arena-addresses-") as tmp:
        path = os.pathsep.join([tmp, str(work), env["LEAN_PATH"]])
        prove_module(Path(tmp), "ArenaCapture", "", body, dict(env, LEAN_PATH=path))
    mode = "ASan and UBSan" if sanitize else "ordinary C"
    print(f"Lean and leanchecker replayed both 100-event address traces from {mode}, "
          "including 306 descriptors and a wrong-owner control in each.", flush=True)


def repeat(work, sanitize, env=None):
    portable, system, slab = arena_capture.capture(work, sanitize, fields=True)
    require(encode(portable) == (work / "arena.json").read_bytes(), "changed portable arena trace")
    provenance_capture.check(work, sanitize)
    if env is not None:
        check_raw(work, env, system, slab, sanitize)
    plain_audit.check(work, sanitize, env, raw_proof)


def check(work, env, sanitize):
    portable, system, slab = arena_capture.capture(work, sanitize, fields=True)
    (work / "arena.json").write_bytes(encode(portable))
    provenance_capture.check(work, sanitize)
    for name, source in sources(work):
        prove_module(work, name, "", source, env)
        print(f"{name} passed Lean and leanchecker.", flush=True)
    check_raw(work, env, system, slab, sanitize)
    plain_audit.check(work, sanitize, env, raw_proof)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--history", required=True, type=Path, metavar="DIR",
                        help="export produced by kvstore_controls.py --export-history")
    parser.add_argument("--sanitize", action="store_true", help="enable ASan and UBSan")
    args = parser.parse_args()
    repeat(args.history, args.sanitize)
