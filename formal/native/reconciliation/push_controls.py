#!/usr/bin/env python3
"""Check that edits to the bounded push break the intended Lean goals.

Use a trusted local rebuild. The archive supplies bytes for comparison
only. Cut each source after the tested proof to exclude cascading errors.
"""
import argparse
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

if __package__:
    from . import caller_archive, push_verify as audit
else:
    import caller_archive
    import push_verify as audit

require = audit.require
EDITS = (
    ("PushAddress", "safe", "word stride for byte columns",
     "(BitVec.ofNat 64 (v c).len) (wide c)", "(BitVec.ofNat 64 (v c).len) true",
     "Type mismatch", "BitVec.toNat (target v b c) = BitVec.toNat (b c) + (v c).len * stride"),
    ("PushHeaders", "copied", "length aliases data pointer",
     "24*c + 16 + i", "24*c + 8 + i",
     "Tactic `rewrite` failed", "some (scratch v b (24 * c + 8 + i)) = some (lane"),
    ("PushHeaders", "before", "load capacity as length",
     "(offset p (24*c + 16)) = some (BitVec", "(offset p (24*c)) = some (BitVec",
     "Application type mismatch", "readUnchanged h.fit value c hc (24 * c)"),
    ("PushHeaders", "resets", "retain one previous row",
     "(fun _ => 0)", "(fun _ => 1)", "Type mismatch", ").len = 1"),
    ("PushFields", "offsets", "unaligned fee load",
     "⟨64,20,8,56⟩", "⟨64,20,8,57⟩",
     "Tactic `decide` proved that the proposition", "reads.all fun a => a.snd.snd"),
    ("PushFields", "payload", "fee aliases quantity",
     "⟨64,20,8,56⟩", "⟨64,20,8,48⟩",
     "Application type mismatch", "read64 m (offset p 56) = some f"),
    ("PushFields", "absence", "nonzero absent assessment",
     "if w21 ≠ 0 then x8 else 0", "if w21 ≠ 0 then x8 else 1",
     "Tactic `rfl` failed", "ac := 1, af := 1"),
    ("PushFrame", "bank", "clobber countdown",
     "if i ≤ 23", "if i ≤ 25",
     "Tactic `rfl` failed", "returned x old scratch slide 25 = x 25"),
    ("PushPayload", "painted", "skip flags byte",
     "paint m v b r 8", "paint m v b r 7",
     "Tactic `rewrite` failed", "paint m v b r 7 q = (append stores v r c).bytes"),
    ("PushCopy", "matched", "shift held vector load",
     "⟨true,0,(19,200),(31,232)⟩", "⟨true,0,(19,208),(31,232)⟩",
     "Tactic `decide` proved that the proposition", "encode pair true"),
    ("PushSteps", "growth", "write full column before growth",
     "walk p r 8 0 u = some (.grow (cold c) (written u p v b r c))",
     "walk p r 8 0 u = some (.grow (cold c) (written u p v b r (c+1)))",
     "Type mismatch", "Exit.grow (cold c)"),
    ("PushSnapshot", "forwarded", "kind pointer used as length",
     "let n ← read64 m (offset (x 1) 16)", "let n ← read64 m (offset (x 1) 8)",
     "Tactic `rewrite` failed", "read64 u.head (offset (x 1) 16)"),
)


def exercise(build, lean_bin):
    env = dict(os.environ, LEAN_PATH=str(build.resolve()))
    rejected = []
    with TemporaryDirectory(prefix="push-controls-") as tmp:
        for module, theorem, label, original, replacement, diagnostic, goal in EDITS:
            path = Path(tmp) / (module + ".lean")
            source = (build / path.name).read_bytes()
            require(source == (audit.HERE / path.name).read_bytes(), "changed local proof " + module)
            source = source.decode()
            ns, printed = audit.PRINTS[module]
            require(theorem in printed.split(), "unreported theorem " + theorem)
            start = source.index("\ntheorem " + theorem + " ") + 1
            prefix = source[:source.index("\n\n", start)]
            require(prefix.count(original) == 1, "missing or ambiguous edit " + label)
            path.write_text(prefix.replace(original, replacement) + "\nend NiuePay." + ns + "\n")
            proc = subprocess.run([lean_bin.resolve() / "lean", "-j1", "-s65536", "--json",
                                   "-DautoImplicit=false", "-DwarningAsError=true", path.name],
                                  cwd=tmp, env=env, text=True, capture_output=True)
            errors = [json.loads(line) for line in proc.stdout.splitlines()]
            first, last = source.count("\n", 0, start) + 1, len(prefix.splitlines())
            require(proc.returncode == 1 and not proc.stderr and len(errors) == 1 and
                    errors[0]["severity"] == "error" and errors[0]["fileName"] == path.name and
                    first <= errors[0]["pos"]["line"] <= errors[0]["endPos"]["line"] <= last and
                    errors[0]["data"].startswith(diagnostic) and goal in errors[0]["data"],
                    f"expected {label} to fail {theorem}: {(proc.stderr + proc.stdout)[:800]}")
            rejected.append(label)
    return rejected


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for key in ("archive", "rebuilt", "lean-bin"):
        p.add_argument("--" + key, type=Path, required=True)
    args = p.parse_args()
    caller_archive.compare_proofs(args.archive / "proof", args.rebuilt)
    print(json.dumps({"lean_changes": exercise(args.rebuilt, args.lean_bin)}, indent=2))
