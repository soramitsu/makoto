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
PROFILE_4 = "makoto-linear/4"
CONTIGUOUS = "makoto-linear/4-contiguous/1"
GUARDED_PUSH = "makoto-linear/4-guarded-push/1"
HOST_EQUALITY = "makoto-linear/4-host-equality/1"
CRYPTO_EQUALITY = "makoto-linear/4-crypto-equality/1"
CLOSED_CONSTRUCTOR = "makoto-linear/4-closed-constructor/1"
GUARDED_DATA = "makoto-linear/4-guarded-data/1"
RECORD_CASES = "makoto-linear/4-record-cases/1"
FINITE_COLLECTIONS = "makoto-linear/4-finite-collections/1"
CONSTRUCTOR_EQUALITY = "makoto-linear/4-constructor-equality/1"
RECORD_SEQUENCES = "makoto-linear/4-record-sequences/1"
FINITE_CONTRACTS = "makoto-linear/4-finite-contracts/1"
CONTRACT_MODELS = "makoto-linear/4-contract-models/1"
SYMBOLIC_MODELS = "makoto-linear/4-symbolic-models/1"
CLOSED_STORE = "makoto-linear/4-closed-store/1"
RECORD_PATHS = "makoto-linear/4-record-paths/1"
STRUCTURAL_WF = "makoto-linear/4-structural-wf/1"
FOLD_STEP = "makoto-linear/4-fold-step/1"
MAP_CANCEL = "makoto-linear/4-map-cancel/1"
MAP_UPDATES = "makoto-linear/4-map-updates/1"
RECORD_CONCAT = "makoto-linear/4-record-concat/1"
JOINED_READS = "makoto-linear/4-joined-reads/1"
BRANCH_READS = "makoto-linear/4-branch-reads/1"
VECTOR_SLICE = "makoto-linear/4-vector-slice/1"
FIELD_SLICE = "makoto-linear/4-field-slice/1"
FRAME_READS = "makoto-linear/4-frame-reads/1"
BIG_INTEGERS = "makoto-linear/4-big-integers/1"
SIGNED_RANGES = "makoto-linear/4-signed-ranges/1"
OFFSET_FRAMES = "makoto-linear/4-offset-frames/1"
PREPARED_PROFILES = (CONTIGUOUS, GUARDED_PUSH, HOST_EQUALITY, CRYPTO_EQUALITY, CLOSED_CONSTRUCTOR,
                     GUARDED_DATA, RECORD_CASES, FINITE_COLLECTIONS, CONSTRUCTOR_EQUALITY,
                     RECORD_SEQUENCES, FINITE_CONTRACTS, CONTRACT_MODELS, SYMBOLIC_MODELS,
                     CLOSED_STORE, RECORD_PATHS, STRUCTURAL_WF, FOLD_STEP, MAP_CANCEL, MAP_UPDATES,
                     RECORD_CONCAT, JOINED_READS, BRANCH_READS, VECTOR_SLICE, FIELD_SLICE,
                     FRAME_READS, BIG_INTEGERS, SIGNED_RANGES, OFFSET_FRAMES)


def canonical(value):
    return json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(",", ":"),
                      allow_nan=False).encode("utf-8")


def tagged(domain, payload):
    return "sha256:" + hashlib.sha256(b"makoto." + domain.encode("ascii") + b".v1\0" + payload).hexdigest()


def file_key(digest):
    if not re.fullmatch(r"sha256:[0-9a-f]{64}", digest):
        raise ValueError(f"invalid evidence digest {digest!r}")
    return digest[7:]


def native_rules(toolchain):
    """The two native identities selected by native_proof::Version::of_rules."""
    profile = toolchain["saniwa_profile"]
    if profile == PROFILE:
        rules, version, language = 1, "3", "0.1.0"
    elif profile == PROFILE_4:
        rules, version, language = 2, "4", "0.2.0"
    else:
        raise ValueError("unknown native profile")
    kernel = toolchain["kernel"]
    if (type(toolchain["ukehi_rules"]) is not int or toolchain["ukehi_rules"] != rules
            or kernel["name"] != "makoto-linear" or kernel["version"] != version
            or kernel["build"] != toolchain["build"]
            or toolchain.get("makoto", language) != language
            or toolchain.get("portfolio", f"linear-elimination/{version}") != f"linear-elimination/{version}"):
        raise ValueError("unexpected native profile, rule version or kernel build")
    return rules


def domain_inputs(definitions, statements, toolchain):
    # ukehi::emit::goal_digest_with binds the rule number to each original
    # statement. Both native profiles use the shipped prelude and no support modules.
    rules = native_rules(toolchain)
    prelude = tagged("prelude", PRELUDE.read_bytes())
    defs = tagged("definitions", definitions.encode("utf-8"))
    goals = []
    seen = set()
    for name, statement in statements:
        if name in seen:
            raise ValueError(f"duplicate source obligation {name}")
        seen.add(name)
        payload = {"definitions": defs, "prelude": prelude, "rules": rules, "statement": statement}
        goals.append((name, tagged("goal", canonical(payload))))
    base = tagged("base", canonical({"definitions": defs, "goals": goals, "kernel": toolchain["build"],
                                     "prelude": prelude, "support": []}))
    return prelude, defs, goals, base


def matches_profile(profile, cert):
    """Check the wire identity. Source replay determines whether a goal
    requires a concrete projection or admits symbolic model preparation.
    """
    if profile not in (PROFILE, PROFILE_4):
        return False
    if "prepared" in cert and (profile != PROFILE_4 or cert["prepared"] is not True):
        return False
    return cert["profile"] == profile or (cert["profile"] in PREPARED_PROFILES and "prepared" in cert)


def check(ofuda, inventory, load):
    prelude, defs, goals, base = domain_inputs(inventory["definitions"], inventory["statements"],
                                               ofuda["toolchain"])
    profile = ofuda["toolchain"]["saniwa_profile"]
    if (prelude, defs, base) != (ofuda["toolchain"]["prelude"], ofuda["definitions"], ofuda["base"]):
        raise ValueError("regenerated prelude, definitions or ordered replay base differs")
    for (name, goal), obligation in zip(goals, ofuda["obligations"], strict=True):
        if (obligation["id"], obligation["goal"], obligation["status"]) != (name, goal, "proved"):
            raise ValueError(f"source obligation {name} differs from the release")
        data = load(file_key(obligation["evidence"]))
        if tagged("evidence", data) != obligation["evidence"]:
            raise ValueError(f"evidence bytes differ for {name}")
        cert = json.loads(data)
        if (not matches_profile(profile, cert)
                or (cert["base"], cert["id"], cert["goal"]) != (base, name, goal)):
            raise ValueError(f"evidence refers to a different profile, goal or replay base for {name}")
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
    return inventory["statements"]


def services_controls(source, old, old_files):
    """Build a rules-2 fixture independently of domain_inputs and reject profile swaps."""
    kernel = old["toolchain"]["build"]
    prelude, defs = old["toolchain"]["prelude"], old["definitions"]
    tc = {"saniwa_profile": PROFILE_4, "ukehi_rules": 2, "build": kernel, "prelude": prelude,
          "makoto": "0.2.0", "portfolio": "linear-elimination/4",
          "kernel": {"name": "makoto-linear", "version": "4", "build": kernel}}
    # Spell the rules-2 input independently of the Lean implementation,
    # including its domain tag, key order and numeric rule version.
    goals = []
    for name, statement in source["statements"]:
        frame = (b'makoto.goal.v1\0{"definitions":' + canonical(defs)
                 + b',"prelude":' + canonical(prelude)
                 + b',"rules":2,"statement":' + canonical(statement) + b'}')
        goals.append([name, "sha256:" + hashlib.sha256(frame).hexdigest()])
    frame = (b'makoto.base.v1\0{"definitions":' + canonical(defs)
             + b',"goals":' + canonical(goals) + b',"kernel":' + canonical(kernel)
             + b',"prelude":' + canonical(prelude) + b',"support":[]}')
    base = "sha256:" + hashlib.sha256(frame).hexdigest()
    files, obligations = {}, []
    for name, goal in goals:
        receipt = canonical({"profile": PROFILE_4, "base": base, "id": name, "goal": goal,
                             "translation": "direct", "prepared": True, "weights": [[1]]})
        address = tagged("evidence", receipt)
        files[file_key(address)] = receipt
        obligations.append({"id": name, "goal": goal, "status": "proved", "evidence": address})
    doc = {"toolchain": tc, "definitions": defs, "base": base, "obligations": obligations}
    if check(doc, source, files.__getitem__) != len(goals):
        raise ValueError("rules-2 identity check lost an obligation")

    # Rehash changed receipts so their rejection depends on the embedded
    # identity, even when the evidence file has the correct content address.
    wrong = [
        (dict(old, toolchain=tc), source, old_files),
        (dict(doc, toolchain=old["toolchain"]), source, files),
        (doc, dict(source, statements=source["statements"][::-1]), files),
        (doc, dict(source, definitions=source["definitions"] + " "), files),
        (dict(doc, obligations=obligations[::-1]), source, files),
    ]
    for change in ({"ukehi_rules": 1}, {"ukehi_rules": 2.0}, {"saniwa_profile": PROFILE},
                   {"saniwa_profile": "makoto-linear/5"}, {"makoto": "0.1.0"},
                   {"portfolio": "linear-elimination/3"}, {"prelude": defs},
                   {"kernel": dict(tc["kernel"], version="3")},
                   {"kernel": dict(tc["kernel"], build=defs)}):
        wrong.append((dict(doc, toolchain=dict(tc, **change)), source, files))

    def replace_first(manifest, objects, cert):
        items = manifest["obligations"]
        other = canonical(cert)
        address = tagged("evidence", other)
        changed = [dict(items[0], evidence=address), *items[1:]]
        return dict(manifest, obligations=changed), source, {**objects, file_key(address): other}

    first = json.loads(files[file_key(obligations[0]["evidence"])])
    legacy = json.loads(old_files[file_key(old["obligations"][0]["evidence"])])
    specialized = []
    for profile in PREPARED_PROFILES:
        cert = dict(first, profile=profile)
        mixed, _, receipts = replace_first(doc, files, cert)
        if check(mixed, source, receipts.__getitem__) != len(goals):
            raise ValueError(f"prepared {profile} certificate lost an obligation")
        wrong.append((dict(doc, toolchain=dict(tc, saniwa_profile=profile)), source, files))
        wrong.append(replace_first(old, old_files, dict(legacy, profile=profile, prepared=True)))
        wrong.append(replace_first(doc, files, {k: v for k, v in cert.items() if k != "prepared"}))
        for change in ({"prepared": False}, {"prepared": 1}, {"profile": profile + "0"}):
            wrong.append(replace_first(doc, files, dict(cert, **change)))
        specialized.append(cert)
    for cert in (first, *specialized):
        for change in ({"profile": PROFILE}, {"base": old["base"]},
                       {"goal": old["obligations"][0]["goal"]}, {"id": goals[1][0]}):
            wrong.append(replace_first(doc, files, dict(cert, **change)))
    for index, (manifest, inputs, objects) in enumerate(wrong, start=1):
        try:
            check(manifest, inputs, objects.__getitem__)
        except ValueError:
            continue
        raise ValueError(f"rules-2 identity mutation {index} passed")
    print(f"Matched rules-2 framing and refused {len(wrong)} native identity mutations.")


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
    goal_v2 = canonical({"prelude": hexhash(prelude), "definitions": hexhash(defs),
                         "rules": 2, "statement": statement})
    base = canonical({"kernel": hexhash(kernel), "prelude": hexhash(prelude), "definitions": hexhash(defs),
                      "support": [], "goals": [[n, hexhash(h)] for n, h in entries]})
    lean_entries = "[" + ",".join(f"({literal(n)},{lean_bytes(h)})" for n, h in entries) + "]"
    source = f"""import audit.NativeProof.ServiceReceipt
open NativeProof.ReceiptIdentity
def main : IO Unit := do
  let goal := goalBytes {lean_bytes(prelude)} {lean_bytes(defs)} {literal(statement)}
  let goalV2 := NativeProof.ServiceReceipt.goalBytes {lean_bytes(prelude)} {lean_bytes(defs)} {literal(statement)}
  let base := baseBytes {lean_bytes(kernel)} {lean_bytes(prelude)} {lean_bytes(defs)} {lean_entries}
  IO.println (",".intercalate ((tagged id "goal" goal).map (fun x => toString x.toNat)))
  IO.println (",".intercalate ((tagged id "goal" goalV2).map (fun x => toString x.toNat)))
  IO.println (",".intercalate ((tagged id "base" base).map (fun x => toString x.toNat)))
"""
    with tempfile.TemporaryDirectory(prefix="makoto-identity-framing-") as tmp:
        unit = Path(tmp) / "Frames.lean"
        unit.write_text(source)
        log = subprocess.check_output(["lean", "--root", tmp, "-DwarningAsError=true", "--run", str(unit)],
                                      cwd=dag.FORMAL, text=True)
    actual = [bytes(map(int, line.split(","))) for line in log.splitlines()]
    if actual != [b"makoto.goal.v1\0" + goal, b"makoto.goal.v1\0" + goal_v2, b"makoto.base.v1\0" + base]:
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
    print("Matched UTF-8 goal framing for both rule versions and the ordered base. All seven identity mutations were refused.")
    services_controls(source, manifest, files)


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
