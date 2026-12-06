"""Seed the ordinary Saniwa release of signed Norito 5d44e692 with untrusted terms.

The two input Lean archives have different declarations and bounds. The verifier
regenerates the destination from its package and replays every candidate. Three
frame obligations use the original signed producer scripts. Run the release and
cross_profile.py afterwards to obtain a verification result.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import tempfile


NATIVE = "9f58958af28be66f650463c6b7e7d3e9cd8c1b11ec7fcbd5335cc9db7ed3295d"
OLD = "a4a35d2ad329cc30b06c5854994f541d511fa4597dc8cbed3b3b4ab020e562b8"
RECENT = "08677d7e6a39a90cc4bf2330c2dd956f2c716e3044ac12b1fe38536bab053161"
PRODUCE = {
    "frame::write_frame#s33.invariant_preserved.2",
    "frame::write_frame#s48.postcondition.1",
    "frame::write_header#s40.invariant_preserved.2",
}
REUSE_OLD = {
    "sha512::widths_and_padding#s6.assert.1", "sha512::widths_and_padding#s13.assert.1",
    "sha512::widths_and_padding#s20.assert.1", "sha512::widths_and_padding#s27.assert.1",
    "sha512::split_message_and_bad_width#s16.assert.1", "frame::seal_frame#s30.postcondition.1",
    "frame::write_header#s40.invariant_entry.2", "sha512::appended#d.refinement.1",
}


def canonical(value):
    return json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode()


def digest(kind, data):
    return "sha256:" + hashlib.sha256(b"makoto." + kind.encode() + b".v1\0" + data).hexdigest()


def load(path, expected):
    raw = path.read_bytes()
    if digest("ofuda", raw) != "sha256:" + expected:
        raise ValueError(f"unexpected Ofuda bytes at {path}")
    return json.loads(raw)


def checked_term(archive, row):
    key = row["evidence"]
    raw = (archive.with_suffix(".evidence") / key.removeprefix("sha256:")).read_bytes()
    if digest("evidence", raw) != key:
        raise ValueError(f"unexpected archived evidence for {row['id']}")
    term = json.loads(raw)
    if term["goal"] != {"id": row["id"], "digest": row["goal"]}:
        raise ValueError(f"unexpected evidence identity for {row['id']}")
    return term


def recent_id(goal):
    # The newer SHA-512 and frame pins each insert two examples before these.
    m = re.fullmatch(r"(sha512|frame)::@example(\d+)(#.*)", goal)
    if m:
        module, index, tail = m.groups()
        if int(index) in (range(3, 9) if module == "sha512" else range(11, 13)):
            return f"{module}::@example{int(index) + 2}{tail}"
    return goal


def rename_goals(term, source, target, archive_rows, ordinals):
    names = []
    for node in term["names"]:
        if node[0] == "a":
            names.append(())
            continue
        parent, leaf = names[node[1]], node[2]
        if parent == ("MakotoPkg", "Goals") and isinstance(leaf, str) and re.fullmatch(r"G[1-9]\d*", leaf):
            original = archive_rows[int(leaf[1:]) - 1]["id"]
            selected = target if original == source else original
            node[2] = "G" + str(ordinals[selected])
        names.append(parent + (leaf,))


def proof_inputs(root):
    scripts = {}
    for name in ["norito", "sha2", "simdutf8"]:
        directory = root / name
        if not (directory / "Kamotsu.toml").is_file():
            raise ValueError(f"missing signed {name} package at {directory}")
        for f in (directory / "proofs").rglob("*.proof"):
            parts = re.split(r"^-- @goal (\S+) sha256:[0-9a-f]{64}[^\S\n]*\n", f.read_text(), flags=re.M)
            for goal, script in zip(parts[1::2], parts[2::2]):
                scripts[goal] = re.sub(r"(?:\n[ \t]*)*\Z", "", script)
    return scripts


def seed(args):
    native, old, recent = (load(p, expected) for p, expected in
                           [(args.native, NATIVE), (args.old, OLD), (args.recent, RECENT)])
    old_rows = {r["id"]: r for r in old["obligations"]}
    recent_rows = {r["id"]: r for r in recent["obligations"]}
    goals = [[r["id"], r["goal"]] for r in native["obligations"]]
    ordinals = {goal: i for i, (goal, _) in enumerate(goals, 1)}
    if list(old_rows) != list(ordinals):
        raise ValueError("the historical and native goal order must agree")
    modules = [f"Makoto/Proof/{s}.lean" for s in ["Auto", "Seq", "SeqSimp", "Termination", "Word", "WordSimp"]]
    fingerprints = {m: digest("source", (args.lean_sources / m).read_bytes()) for m in modules}
    library = digest("proof-library", canonical(list(fingerprints.items())))
    base = digest("base", canonical({
        "definitions": native["definitions"], "goals": goals, "kernel": old["toolchain"]["kernel"]["build"],
        "prelude": native["toolchain"]["prelude"],
        "support": [["Makoto.Proof.Termination", fingerprints["Makoto/Proof/Termination.lean"]]],
    }))
    scripts = proof_inputs(args.packages)
    if args.cache.exists() or args.cache.is_symlink():
        raise FileExistsError(f"choose an unused candidate cache path: {args.cache}")
    args.cache.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix=f".{args.cache.name}-", dir=args.cache.parent) as temporary:
        staging = Path(temporary) / "cache"
        staging.mkdir()
        for goal, target in goals:
            if goal in PRODUCE:
                continue
            original = old_rows[goal]
            newer = recent_id(goal)
            if original["goal"] == target or goal in REUSE_OLD or newer not in recent_rows:
                term = checked_term(args.old, original)
                if original["goal"] != target:
                    updates = {"65535": "67108864", str(2**64 - 65535): str(2**64 - 67108864)}
                    for expr in term["exprs"]:
                        if expr[0] == "n" and expr[1] in updates:
                            expr[1] = updates[expr[1]]
            else:
                term = checked_term(args.recent, recent_rows[newer])
                rename_goals(term, newer, goal, recent["obligations"], ordinals)
            term["base"] = base
            term["goal"] = {"id": goal, "digest": target}
            first = None
            # The compiler picks the exact plan key and replays the corresponding bytes.
            for script in [scripts[goal]] if goal in scripts else ["ukehi_auto", "ukehi_arith", "ukehi_bits", "ukehi_compute"]:
                key = digest("tool", canonical({"base": base, "goal": goal, "portfolio": "ukehi_auto/1",
                     "proof_library": library, "script": digest("script", script.encode())}))
                path = staging / key.removeprefix("sha256:")
                if first is None:
                    path.write_bytes(canonical(term))
                    first = path
                else:
                    os.link(first, path)
        staging.rename(args.cache)
    print(f"Prepared {len(goals) - len(PRODUCE)} untrusted candidates and left {len(PRODUCE)} goals for Saniwa production.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    paths = {
        "native": "native 2,747-goal Ofuda 9f58958a… for the target propositions",
        "old": "archived 2,747-goal Lean Ofuda a4a35d2a… and its adjacent .evidence directory",
        "recent": "archived 2,804-goal Lean Ofuda 08677d7e… and its adjacent .evidence directory",
        "packages": "directory containing the original signed norito, sha2 and simdutf8 packages",
        "lean-sources": "formal/lean directory from the release toolchain sources",
        "cache": "new directory to publish atomically as KAMOTSU_EVIDENCE_CACHE",
    }
    for name, description in paths.items():
        parser.add_argument("--" + name, required=True, type=Path, help=description)
    seed(parser.parse_args())


if __name__ == "__main__":
    main()
