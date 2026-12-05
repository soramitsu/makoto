"""Recompute each released goal, replay base and evidence identity from its original inputs."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

import dag_witness as dag

PRELUDE = dag.FORMAL / "Makoto/Prelude.lean"
OBSERVER = "native_proof::audit::export_identity_inventory"
PROFILE = "makoto-linear/3"


def canonical(value):
    return json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(",", ":"),
                      allow_nan=False).encode("utf-8")


def tagged(domain, payload):
    return "sha256:" + hashlib.sha256(b"makoto." + domain.encode("ascii") + b".v1\0" + payload).hexdigest()


def file_key(digest):
    if not re.fullmatch(r"sha256:[0-9a-f]{64}", digest):
        raise ValueError(f"invalid evidence digest {digest!r}")
    return digest[7:]


def domain_inputs(definitions, statements, toolchain):
    if (toolchain["saniwa_profile"] != PROFILE or toolchain["ukehi_rules"] != 1
            or toolchain["kernel"]["name"] != "makoto-linear" or toolchain["kernel"]["version"] != "3"
            or toolchain["kernel"]["build"] != toolchain["build"]):
        raise ValueError("unexpected native profile, rule version or kernel build")
    prelude = tagged("prelude", PRELUDE.read_bytes())
    defs = tagged("definitions", definitions.encode("utf-8"))
    goals = []
    seen = set()
    for name, statement in statements:
        if name in seen:
            raise ValueError(f"duplicate source obligation {name}")
        seen.add(name)
        payload = {"definitions": defs, "prelude": prelude, "rules": 1, "statement": statement}
        goals.append((name, tagged("goal", canonical(payload))))
    base = tagged("base", canonical({"definitions": defs, "goals": goals, "kernel": toolchain["build"],
                                     "prelude": prelude, "support": []}))
    return prelude, defs, goals, base


def check(ofuda, inventory, load):
    prelude, defs, goals, base = domain_inputs(inventory["definitions"], inventory["statements"],
                                               ofuda["toolchain"])
    if (prelude, defs, base) != (ofuda["toolchain"]["prelude"], ofuda["definitions"], ofuda["base"]):
        raise ValueError("regenerated prelude, definitions or ordered replay base differs")
    for (name, goal), obligation in zip(goals, ofuda["obligations"], strict=True):
        if (obligation["id"], obligation["goal"], obligation["status"]) != (name, goal, "proved"):
            raise ValueError(f"source obligation {name} differs from the release")
        data = load(file_key(obligation["evidence"]))
        if tagged("evidence", data) != obligation["evidence"]:
            raise ValueError(f"evidence bytes differ for {name}")
        cert = json.loads(data)
        if (cert["profile"], cert["base"], cert["id"], cert["goal"]) != (PROFILE, base, name, goal):
            raise ValueError(f"evidence refers to a different goal or replay base for {name}")
    return len(goals)


def audit(package, archive, harness):
    with tempfile.TemporaryDirectory(prefix="makoto-goal-identity-") as tmp:
        out = Path(tmp) / "statements.json"
        env = dict(os.environ, MAKOTO_AUDIT_PACKAGE=str(package.resolve()), MAKOTO_AUDIT_TRACE=str(out))
        subprocess.run([harness, "--exact", OBSERVER, "--ignored"], check=True, env=env)
        inventory = json.loads(out.read_bytes())
    manifest = json.loads(archive.read_bytes())
    evidence = archive.with_suffix(".evidence")
    count = check(manifest, inventory, lambda key: (evidence / key).read_bytes())
    print(f"Matched {count} ordered statements and evidence objects in replay base {manifest['base']}.")


def controls():
    """Compare the Lean byte framing to the canonical JSON and SHA inputs."""
    statement = '∀ (x : Int),\n  ("tag" = "\\") → x ≥ 0'
    entries = [("main::f#s1", bytes(range(32))), ("名前\tβ", bytes(reversed(range(32))))]
    kernel, prelude, defs = (bytes([n]) * 32 for n in (3, 4, 5))

    def hexhash(data):
        return "sha256:" + data.hex()

    def literal(value):
        return json.dumps(value, ensure_ascii=False)

    def lean_bytes(data):
        return "[" + ",".join(map(str, data)) + "]"

    goal = canonical({"prelude": hexhash(prelude), "definitions": hexhash(defs),
                      "rules": 1, "statement": statement})
    base = canonical({"kernel": hexhash(kernel), "prelude": hexhash(prelude), "definitions": hexhash(defs),
                      "support": [], "goals": [[n, hexhash(h)] for n, h in entries]})
    lean_entries = "[" + ",".join(f"({literal(n)},{lean_bytes(h)})" for n, h in entries) + "]"
    source = f"""import audit.NativeProof.ReceiptIdentity
open NativeProof.ReceiptIdentity
def main : IO Unit := do
  let goal := goalBytes {lean_bytes(prelude)} {lean_bytes(defs)} {literal(statement)}
  let base := baseBytes {lean_bytes(kernel)} {lean_bytes(prelude)} {lean_bytes(defs)} {lean_entries}
  IO.println (",".intercalate ((tagged id "goal" goal).map (fun x => toString x.toNat)))
  IO.println (",".intercalate ((tagged id "base" base).map (fun x => toString x.toNat)))
"""
    with tempfile.TemporaryDirectory(prefix="makoto-identity-framing-") as tmp:
        unit = Path(tmp) / "Frames.lean"
        unit.write_text(source)
        log = subprocess.check_output(["lean", "--root", tmp, "-DwarningAsError=true", "--run", str(unit)],
                                      cwd=dag.FORMAL, text=True)
    actual = [bytes(map(int, line.split(","))) for line in log.splitlines()]
    if actual != [b"makoto.goal.v1\0" + goal, b"makoto.base.v1\0" + base]:
        raise ValueError("Lean and the independent source identity encoder disagree")

    tc = {"saniwa_profile": PROFILE, "ukehi_rules": 1, "build": hexhash(kernel),
          "kernel": {"name": "makoto-linear", "version": "3", "build": hexhash(kernel)}}
    source = {"definitions": "def f := 1\n", "statements": [(n, statement + n) for n, _ in entries]}
    tc["prelude"], definitions, goals, base = domain_inputs(source["definitions"], source["statements"], tc)
    files = {}
    obligations = []
    for name, goal in goals:
        receipt = canonical({"profile": PROFILE, "base": base, "id": name, "goal": goal,
                             "translation": "direct", "weights": [[1]]})
        address = tagged("evidence", receipt)
        files[file_key(address)] = receipt
        obligations.append({"id": name, "goal": goal, "status": "proved", "evidence": address})
    manifest = {"toolchain": tc, "definitions": definitions, "base": base, "obligations": obligations}
    if check(manifest, source, files.__getitem__) != len(entries):
        raise ValueError("identity check lost an obligation")
    foreign = json.loads(next(iter(files.values())))
    foreign["goal"] = goals[1][1]
    swapped = canonical(foreign)
    address = tagged("evidence", swapped)
    pair = [dict(obligations[0], evidence=address), obligations[1]]
    altered = [
        (manifest, dict(source, definitions="def f := 2\n"), files),
        (manifest, dict(source, statements=source["statements"][::-1]), files),
        (manifest, dict(source, statements=source["statements"][:1] * 2), files),
        (dict(manifest, obligations=obligations[::-1]), source, files),
        (dict(manifest, base=goals[0][1]), source, files),
        (dict(manifest, obligations=pair), source, {**files, file_key(address): swapped}),
        (manifest, source, {k: v+b" " for k,v in files.items()}),
    ]
    for index, (doc, inputs, objects) in enumerate(altered, start=1):
        try:
            check(doc, inputs, objects.__getitem__)
        except ValueError:
            continue
        raise ValueError(f"identity mutation {index} passed")
    print("Matched UTF-8 goal and ordered base framing. All seven identity mutations were refused.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--controls", action="store_true", help="compare byte encodings and run refusal cases")
    parser.add_argument("--package", type=Path)
    parser.add_argument("--ofuda", type=Path)
    parser.add_argument("--harness", type=Path, help="matching kamotsu lib-test executable")
    args = parser.parse_args()
    if args.controls:
        controls()
    if args.package is None and args.ofuda is None and args.controls:
        return
    if args.package is None or args.ofuda is None:
        parser.error("supply both --package and --ofuda to audit a release")
    audit(args.package, args.ofuda, (args.harness or dag.lib_test_harness()).resolve(strict=True))


if __name__ == "__main__":
    main()
