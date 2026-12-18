"""Audit the encoding and release bindings of makoto-linear/5 closed-test receipts.

The Ofuda supplies the ordered goal digests. Only source verification can
regenerate those goals, establish test eligibility and check the claimed
execution. Modular evidence is checked here only for routing and identity.
"""
import argparse
import json
from pathlib import Path
import re

import receipt_identity as identity
from receipt_identity import canonical, file_key, tagged


PROFILE = "makoto-linear/5"
MAX_BYTES = 1 << 20
MAX_STEPS = 100_000_000
COMMON = {"profile", "base", "id", "goal", "translation"}
ASSERTION = re.compile(r"s(0|[1-9][0-9]*)\.assert\.1")
RESERVED = (b'"closed_test"', b'"test_reduction"', canonical(PROFILE))
IDENTIFIER = re.compile(r"[a-zA-Z_][a-zA-Z_0-9]*")


def integer(text):
    value = int(text)
    if not -(1 << 63) <= value < (1 << 63):
        raise ValueError("integer outside canonical signed range")
    return value


def noninteger(text):
    raise ValueError(f"invalid JSON number {text!r}")


def decode(data):
    obj = json.loads(data.decode("utf-8"), parse_int=integer, parse_float=noninteger,
                     parse_constant=noninteger)
    # Exact re-encoding also catches duplicate members, negative zero,
    # gratuitous escapes, trailing whitespace and noncanonical key order.
    if not isinstance(obj, dict) or canonical(obj) != data:
        raise ValueError("expected a canonical JSON object")
    return obj


def replay_base(manifest):
    tc = manifest["toolchain"]
    build = tc["build"]
    file_key(build)
    file_key(manifest["definitions"])
    if (tc["saniwa_profile"] != PROFILE or tc["makoto"] != "0.2.0"
            or tc["portfolio"] != "linear-elimination/5" or tc["ukehi_rules"] != 3
            or tc["kernel"] != {"name": "makoto-linear", "version": "5", "build": build}
            or tc["proof_library"] != tagged("proof-library", b"[]")
            or tc["prelude"] != tagged("prelude", identity.PRELUDE.read_bytes())):
        raise ValueError("unexpected rules, kernel or native toolchain identity")
    goals = [(row["id"], row["goal"]) for row in manifest["obligations"]]
    if len({name for name, _ in goals}) != len(goals):
        raise ValueError("duplicate obligation")
    for _, digest in goals:
        file_key(digest)
    return tagged("base", canonical({"definitions": manifest["definitions"], "goals": goals,
                                     "kernel": build, "prelude": tc["prelude"], "support": []}))


def function_name(item):
    """The syntactic 0.2 item forms allow nested types and synthetic names."""
    module, _, name = item.partition("::")
    if not IDENTIFIER.fullmatch(module) or module == "_":
        return False
    if IDENTIFIER.fullmatch(name):
        return name != "_"
    if name.strip(": ") != name or ":::" in name or not re.search("[a-zA-Z]", name):
        return False
    stack = []
    pairs = {"<": ">", "[": "]", "(": ")"}
    for token in re.findall(r"\{closure#(?:0|[1-9][0-9]*)\}|\{fn#[a-f0-9]{16}\}| as |[a-zA-Z0-9_:,;]+|.", name, re.S):
        if token in pairs:
            stack.append(pairs[token])
        elif token in pairs.values():
            if not stack or stack.pop() != token:
                return False
        elif token == " as ":
            if not stack or stack[-1] != ">":
                return False
        elif token.startswith("{closure#"):
            if int(token[9:-1]) >= 1 << 32:
                return False
        elif not token.startswith("{fn#") and not re.fullmatch(r"[a-zA-Z0-9_:,;]+", token):
            return False
    return not stack


def reduction(data, base, row):
    """Return a closed-test count pair or None for the separate modular reader."""
    if len(data) > MAX_BYTES:
        raise ValueError("oversized evidence")
    cert = decode(data)
    if not COMMON <= cert.keys() or (cert["base"], cert["id"], cert["goal"]) != (base, row["id"], row["goal"]):
        raise ValueError("different replay base, obligation or goal")
    if cert["profile"] != PROFILE:
        # The other disjunct uses the existing /4 checker, including its
        # prepared subprofiles. Never admit a reduction inside a component
        # or derivation. Each reserved token has a unique canonical spelling.
        if (not identity.matches_profile(identity.PROFILE_4, cert)
                or not isinstance(cert["translation"], str) or "weights" not in cert
                or any(token in data for token in RESERVED)):
            raise ValueError("invalid modular routing")
        return None
    if cert.keys() != COMMON | {"test_reduction"} or cert["translation"] != "closed_test":
        raise ValueError("expected a standalone closed-test receipt")
    item, _, suffix = row["id"].rpartition("#")
    site = ASSERTION.fullmatch(suffix)
    if row["class"] != "assert" or not site or int(site[1]) >= 1 << 32 or not function_name(item):
        raise ValueError("expected a direct assertion site")
    counts = cert["test_reduction"]
    if not isinstance(counts, dict) or counts.keys() != {"steps", "visits"}:
        raise ValueError("unexpected test reduction fields")
    steps, visits = counts["steps"], counts["visits"]
    # Each assertion consumes one step and at least the final return is
    # distinct. Zero visits can be legitimate in an untaken branch.
    if type(steps) is not int or type(visits) is not int or not 0 <= visits < steps <= MAX_STEPS:
        raise ValueError("impossible reduction counts")
    return steps, visits


def check(manifest, load):
    rows = manifest["obligations"]
    base = replay_base(manifest)
    if manifest["base"] != base:
        raise ValueError("ordered replay base differs")
    summary = {"proved": len(rows), "total": len(rows), "assumed": 0, "open": 0}
    if manifest["assumptions"] != [] or canonical(manifest["summary"]) != canonical(summary):
        raise ValueError("expected a fully proved release with an empty assumption ledger")
    totals = {}
    closed = unvisited = 0
    for row in rows:
        name = row["id"]
        if row["status"] != "proved" or row["depends_on"] != [] or row["axioms"] != []:
            raise ValueError(f"{name} lacks unconditional evidence")
        data = load(file_key(row["evidence"]))
        if tagged("evidence", data) != row["evidence"]:
            raise ValueError(f"{name} evidence digest differs")
        try:
            counts = reduction(data, base, row)
        except ValueError as exc:
            raise ValueError(f"{name} — {exc}") from exc
        if counts is None:
            continue
        steps, visits = counts
        item = name.rsplit("#", 1)[0]
        previous, seen = totals.get(item, (steps, 0))
        if steps != previous or seen + visits >= steps:
            raise ValueError(f"{item} has inconsistent counts across sites")
        totals[item] = (steps, seen + visits)
        closed += 1
        unvisited += visits == 0
    return closed, len(totals), unvisited, len(rows) - closed


def audit(path):
    def load(key):
        with (path.with_suffix(".evidence") / key).open("rb") as stream:
            return stream.read(MAX_BYTES + 1)

    closed, tests, unvisited, modular = check(decode(path.read_bytes()), load)
    print(f"{path} — closed-test receipts {closed}, tests {tests}, "
          f"claims of zero visits {unvisited}, modular bindings {modular}.")


def controls():
    build = tagged("tool", b"fixture")
    tc = {"makoto": "0.2.0", "build": build, "saniwa_profile": PROFILE, "ukehi_rules": 3,
          "kernel": {"build": build, "name": "makoto-linear", "version": "5"},
          "proof_library": tagged("proof-library", b"[]"), "portfolio": "linear-elimination/5",
          "prelude": tagged("prelude", identity.PRELUDE.read_bytes())}
    names = ["m::test#s3.assert.1", "m::test#s7.assert.1", "m::helper#d.spec_wf.1"]
    rows = [{"id": name, "goal": tagged("goal", name.encode()), "status": "proved",
             "class": name.split(".")[-2], "depends_on": [], "axioms": []} for name in names]
    manifest = {"toolchain": tc, "definitions": tagged("definitions", b""), "obligations": rows,
                "assumptions": [], "summary": {"proved": 3, "total": 3, "open": 0, "assumed": 0}}
    base = manifest["base"] = replay_base(manifest)
    cert = {"profile": PROFILE, "translation": "closed_test", "base": base, "id": names[0],
            "goal": rows[0]["goal"], "test_reduction": {"steps": 9, "visits": 3}}
    other = dict(cert, id=names[1], goal=rows[1]["goal"], test_reduction={"steps": 9, "visits": 0})
    modular = {"profile": identity.PROFILE_4, "translation": "direct", "base": base,
               "id": names[2], "goal": rows[2]["goal"], "weights": [[1]]}
    files = {}

    def bind(row, data):
        row["evidence"] = tagged("evidence", data)
        files[file_key(row["evidence"])] = data

    for row, receipt in zip(rows, (cert, other, modular)):
        bind(row, canonical(receipt))
    if check(manifest, files.__getitem__) != (2, 1, 1, 1):
        raise ValueError("incorrect classification of mixed evidence")
    prepared = dict(modular, profile=identity.CONTIGUOUS, prepared=True)
    if reduction(canonical(prepared), base, rows[2]) is not None:
        raise ValueError("prepared arithmetic misrouted to the closed-test rule")
    rejected = 0

    def refuse(label, changed):
        nonlocal rejected
        try:
            check(changed, files.__getitem__)
        except ValueError:
            rejected += 1
            return
        raise ValueError(f"accepted mutation {label}")

    def mutate(label, data, index=0):
        # Re-address the changed bytes so a digest mismatch cannot mask an
        # error in shape, routing or count checks.
        changed = [dict(row) for row in rows]
        bind(changed[index], data)
        refuse(label, dict(manifest, obligations=changed))

    # Isolate the inclusive byte and step bounds from digest mismatches.
    at_limit = dict(cert, test_reduction={"steps": MAX_STEPS, "visits": 3})
    long_id = names[0].replace("test", "test" + "x" * (MAX_BYTES - len(canonical(at_limit))))
    sized = canonical(dict(at_limit, id=long_id))
    if len(sized) != MAX_BYTES or reduction(sized, base, dict(rows[0], id=long_id)) != (MAX_STEPS, 3):
        raise ValueError("inclusive receipt limits rejected")
    for bad_id in ["x" + long_id, "m::test#s4294967296.assert.1", "m::test#s01.assert.1",
                   "m::test#s1.assert.2", "m::test#d.assert.1", "m::@example1#s0.assert.1",
                   "m::test#s0#s1.assert.1", "m::test<u8#s1.assert.1"]:
        try:
            reduction(canonical(dict(at_limit, id=bad_id)), base, dict(rows[0], id=bad_id))
        except ValueError:
            rejected += 1
        else:
            raise ValueError("accepted oversized evidence or invalid assertion site")

    raw = canonical(cert)
    for label, data in {
        "bad UTF-8": raw + b"\xff", "suffix": raw + b" ", "second object": raw + raw,
        "duplicate": b'{"base":' + canonical(base) + b',' + raw[1:],
        "negative zero": raw.replace(b'"visits":3', b'"visits":-0'),
        "escape": raw.replace(b"closed_test", b"closed\\u005ftest"),
        "key order": json.dumps(cert, separators=(",", ":")).encode(),
    }.items():
        mutate(label, data)
    for key in cert:
        mutate(f"missing {key}", canonical({k: v for k, v in cert.items() if k != key}))
    for key, value in {"base": build, "goal": build, "id": names[1], "translation": "direct",
                       "profile": identity.PROFILE_4, "weights": [], "prepared": False, "steps": []}.items():
        mutate(key, canonical(dict(cert, **{key: value})))
    for counts in [None, [], {}, {"steps": 9}, {"steps": 9, "visits": 0, "held": True},
                   *({"steps": n, "visits": 0} for n in [True, 0, 9.0, 8, MAX_STEPS + 1, 1 << 63]),
                   *({"steps": 9, "visits": n} for n in [False, -1, 1.0, "1", 9, 10])]:
        mutate(str(counts), canonical(dict(cert, test_reduction=counts)))
    mutate("inconsistent total visits", canonical(dict(other, test_reduction={"steps": 9, "visits": 6})), 1)
    mutate("declaration", canonical(dict(cert, id=names[2], goal=rows[2]["goal"])), 2)
    for field in [{"profile": PROFILE}, {"translation": "closed_test"}, {"components": ["closed_test"]},
                  {"steps": [{"by": "closed_test"}]}, {"test_reduction": cert["test_reduction"]},
                  {"profile": identity.PROFILE}, {"profile": identity.CONTIGUOUS}]:
        mutate(str(field), canonical(dict(modular, **field)), 2)
    for key, value in {"saniwa_profile": identity.PROFILE_4, "makoto": "0.1.0", "ukehi_rules": 2,
                       "kernel": dict(tc["kernel"], build=base), "portfolio": "linear-elimination/4"}.items():
        refuse(key, dict(manifest, toolchain=dict(tc, **{key: value})))
    for key, value in {"class": "termination", "status": "open", "evidence": rows[1]["evidence"],
                       "depends_on": ["assumption"], "axioms": ["unproved_claim"]}.items():
        refuse(key, dict(manifest, obligations=[dict(rows[0], **{key: value}), *rows[1:]]))
    refuse("reordered", dict(manifest, obligations=rows[::-1]))
    refuse("duplicate", dict(manifest, obligations=[rows[0], rows[0], rows[2]]))
    refuse("definitions", dict(manifest, definitions=build))
    refuse("ledger", dict(manifest, assumptions=["assumption"]))
    bad_files = dict(files)
    bad_files[file_key(rows[0]["evidence"])] = raw + b" "
    try:
        check(manifest, bad_files.__getitem__)
    except ValueError:
        rejected += 1
    else:
        raise ValueError("accepted changed evidence bytes")
    # This fabricated visit count remains plausible. Only regenerating the
    # program and reducing the test can determine the true count.
    bind(rows[0], canonical(dict(cert, test_reduction={"steps": 9, "visits": 2})))
    if check(manifest, files.__getitem__) != (2, 1, 1, 1):
        raise ValueError("a plausible count was treated as an execution verdict")
    print(f"Rejected {rejected} mutations. A re-addressed plausible count remained structurally valid.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--controls", action="store_true")
    parser.add_argument("--ofuda", type=Path, action="append", default=[])
    args = parser.parse_args()
    if not args.controls and not args.ofuda:
        parser.error("supply --controls or --ofuda FILE")
    try:
        if args.controls:
            controls()
        for path in args.ofuda:
            audit(path)
    except (ValueError, KeyError, TypeError, OSError, RecursionError, AttributeError) as exc:
        parser.exit(1, f"Receipt audit failed — {exc}\n")
    print("Encoding and identity checks only. Source goals, eligibility and execution claims require proof replay.")


if __name__ == "__main__":
    main()
