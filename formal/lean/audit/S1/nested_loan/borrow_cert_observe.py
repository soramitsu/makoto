"""Obtain six native releases, raw certificates and production host calls."""
from hashlib import sha256
import gzip
import json
import os
from pathlib import Path
import subprocess
import sys
import tomllib

import borrow_chain as chain
import borrow_gate as gate
import borrow_indices as indices
import borrow_archive as archive

sys.path.insert(0, str(chain.HERE.parent.parent / "NativeProof"))
import field_slice_receipt as field
from field_slice_receipt import mixed, identity

HARNESS = "1220c484d8caa4f12ca9ef2a532d71cf099b7448460c4d3e6f7e9f15138c8cbd"
SOURCES = {"Kamotsu.toml": "manifest", "src/main.mkt": "module", "src/main.spec.mkt": "spec"}
INDICES = range(6)
tagged, canonical = identity.tagged, identity.canonical


def sha(path):
    return sha256(path.read_bytes()).hexdigest()


def write(path, raw):
    path.parent.mkdir(exist_ok=True, parents=True)
    with path.open("xb") as out:
        out.write(raw)


def run(stage, tool, env, *args):
    result = subprocess.run([tool, "--message-format", "json", *args], cwd=stage,
                            env=env, capture_output=True)
    if result.returncode:
        raise RuntimeError((result.stderr + result.stdout).decode()[-2000:])
    records = [json.loads(row) for row in result.stdout.splitlines()]
    kind = "verify" if args[0] == "verify" else "release"
    event, = [r for r in records if r["kind"] == kind]
    keys = ["kind", "ofuda", "artifact", "reviewed",
            "outcome" if kind == "verify" else "obligations"]
    return {k: event[k] for k in keys}


def collect(work, folder, bundle, tool, harness):
    env = dict(os.environ, PATH=str(work / "empty"), ELAN_HOME=str(work / "absent"),
               KAMOTSU_EVIDENCE_CACHE="off", KAMOTSU_JOBS="1")
    initial = {"compiler": sha(tool), "harness": sha(harness)}
    for k in INDICES:
        report = []
        saved = folder / f"Index{k}"
        for mode in ("ordinary", "locked"):
            stage = work / f"Index{k}" / mode
            release = stage / "target/release"
            src = (bundle / f"s1/nested-indices/Index{k}.mkt").read_bytes()
            write(stage / "src/main.mkt", src)
            write(stage / "src/main.spec.mkt", b"")
            write(stage / "Kamotsu.toml", (chain.nested.HERE / "fixture/Kamotsu.toml").read_bytes())
            flags = []
            if mode == "locked":
                write(stage / "Kamotsu.lock", files["Kamotsu.lock"])
                flags.append("--locked")
            report.append(run(stage, tool, env, "build", "--release", "--unreviewed", *flags))
            report.append(run(stage, tool, env, "verify", "--unreviewed",
                              "target/release/arith.ofuda", "target/release/arith"))
            data = {str(path.relative_to(release)): path.read_bytes()
                    for path in release.rglob("*") if path.is_file()}
            data["Kamotsu.lock"] = (stage / "Kamotsu.lock").read_bytes()
            if mode == "locked" and data != files:
                raise ValueError("different locks, binary, Ofuda or evidence after locked rebuild")
            files = data
        for name, raw in files.items():
            write(saved / name, raw)
        write(saved / "verification.json", canonical(report))
        traces = []
        for obligation in json.loads(files["arith.ofuda"])["obligations"]:
            raw = release / "arith.evidence" / identity.file_key(obligation["evidence"])
            path = stage / f"trace{len(traces)+1}.json"
            obs = dict(env, MAKOTO_AUDIT_PACKAGE=str(stage), MAKOTO_AUDIT_GOAL=obligation["id"],
                       MAKOTO_AUDIT_EVIDENCE=str(raw), MAKOTO_AUDIT_TRACE=str(path))
            subprocess.run([harness, "--ignored", "--exact", mixed.dag.TEST], cwd=stage, env=obs,
                           check=True, stdout=subprocess.DEVNULL)
            traces.append(json.loads(path.read_bytes()))
        write(saved / "observed.json.gz", gzip.compress(canonical(traces), mtime=0))
        print(f"Index {k} verified twice with identical outputs and observed 16 receipts.", flush=True)
    controls(work, folder, bundle, tool, env)
    if {"compiler": sha(tool), "harness": sha(harness)} != initial:
        raise ValueError("executable changed during qualification")
    write(folder / "tools.json", canonical(initial))


# Direct lowering retains these binding columns and top-level premises.
DIRECT = {1: (range(4), [1, 4]), 2: (range(5), [1, 4]), 3: ([], [1]),
          6: (range(1, 4), [1, 7, 10]), 8: (range(1, 6), [1, 7, 10, 16]),
          15: (range(2), [1]), 16: (range(3), [1])}
BOUNDS = (4, 5, 7, 11, 14)
TRANSFERS = (12, 13)
SLICES = (9, 10)
SHAPES = {8: (1, 22), 9: (2, 21), 10: (2, 21), 15: (1, 7), 16: (1, 12)}
OFUDA = (
    "2017fea0a6475a9a4adde81baa202f1e2b6f658efd26fa4d4a6d92de77a8d54d",
    "4717f542ba1744b96420222ec3f273ac356826ad77c8eb914abc61286419bf16",
    "6187ab5c0606dfc7084e8d3fbe3aec6c1f9bb4c21a3e1c15c5c7d751d96e172f",
    "768bc78321b5bddbeb464108747a2c38f1406bd34a918591be0d7314df83099c",
    "a6959b69e1453d781c4fe6195cf6efc8684d0a73852f4446ffd0780e330235d6",
    "3a1ff415b31d65e0971b1837b04810b5f2c50f57e2ca88c83e3a322bd6a6ab84",
)


def read(path):
    raw = path.read_bytes()
    data = json.loads(raw)
    if raw != canonical(data):
        raise ValueError(f"noncanonical bytes for {path.name}")
    return data


def row(i, goal, trace, ofuda, data, definitions):
    cert = json.loads(data)
    original = trace["goal"]
    selector = "bounds" if i in BOUNDS else "congruence" if i in TRANSFERS else "direct"
    if i not in (*DIRECT, *SLICES, *BOUNDS, *TRANSFERS):
        raise ValueError(f"unreviewed receipt {i}")
    source = {"base": ofuda["base"], "id": goal["id"], "goal": goal["digest"]}
    profile = identity.FIELD_SLICE if i in SLICES else identity.PROFILE_4
    expected = dict(source, profile=profile, translation=selector, weights=trace["weights"])
    if i in SLICES:
        expected["prepared"] = True
    if (canonical(expected) != data or trace["selector"] != selector
            or trace["id"] != goal["id"] or trace["digest"] != goal["digest"]
            or trace["definitions"] != definitions or trace["statement"] != goal["statement"]
            or original["statement"] != goal["statement"]
            or [b[0] for b in original["binders"]] != goal["binders"]
            or len(original["hyps"]) != len(goal["hyps"])
            or not all(h in goal["statement"] for h in original["hyps"])
            or not goal["statement"].endswith(original["claim"])
            or any(trace["expected"][k] != v for k, v in source.items())):
        raise ValueError(f"wrong source, certificate or selector at {i}")
    # The old observer reports a constant /3 in expected.profile.
    # Certificate profile and preparation are checked from the real bytes.
    if i in SLICES:
        matrices, _ = field.observe(trace, goal, ofuda, data, definitions, i-9)
    else:
        matrices = [[[mixed.dag.integer(x) for x in r] for r in b] for b in trace["branches"]]
        if i in DIRECT:
            columns, excluded = DIRECT[i]
            dag, = trace["dags"]
            kept = [j not in excluded for j in range(1, len(goal["hyps"])+1)]
            if (dag["goal"] != original or dag["branches"] != trace["branches"]
                    or dag["columns"] != list(columns) or dag["included"] != kept):
                raise ValueError(f"changed direct premises or columns at {i}")
        elif trace["dags"]:
            raise ValueError("unexpected lowering graph on a selector shortcut")
    branches, rows = SHAPES.get(i, (1, 1))
    columns = 5 if i in SLICES else len(DIRECT.get(i, ([], []))[0])
    if (len(matrices) != branches or any(len(m) != rows or any(len(r) != columns+1 for r in m)
                                       for m in matrices)):
        raise ValueError("unexpected dimensions")
    for m, ws, call in zip(matrices, cert["weights"], trace["calls"], strict=True):
        if mixed.core.matrix(m, ws)[0] != call:
            raise ValueError(f"host call differs from signed matrix or weights at {i}")
    return dict(goal=goal, data=data, cert=cert, matrices=matrices, calls=trace["calls"])


def release(saved, k, src, raw, goals, definitions):
    ofuda = read(saved / "arith.ofuda")
    release = tagged("ofuda", (saved / "arith.ofuda").read_bytes())
    binary = (saved / "arith").read_bytes()
    code = tagged("artifact", binary)
    steps = [{"kind": "release", "artifact": code, "ofuda": release,
              "reviewed": False, "obligations": 16},
             {"kind": "verify", "artifact": code, "ofuda": release,
              "reviewed": False, "outcome": "accepted"}]
    evidence = saved / "arith.evidence"
    files = {row["evidence"][7:] for row in ofuda["obligations"]}
    inputs = [(chain.nested.HERE / "fixture/Kamotsu.toml").read_bytes(), src, b""]
    manifest = [{"path": name, "role": role, "digest": tagged("source", data)}
                for (name, role), data in zip(SOURCES.items(), inputs, strict=True)]
    toolchain = ofuda["toolchain"]
    if (release != "sha256:" + OFUDA[k] or read(saved / "verification.json") != steps * 2
            or ofuda["sources"] != dict(files=manifest, tree=tagged("source-tree", canonical(manifest)))
            or ofuda["core"] != tagged("core", raw) or ofuda["stage"] != "S0"
            or ofuda["artifact"] != dict(name="arith", digest=code, size=len(binary))
            or ofuda["assumptions"] or any(g["axioms"] or g["depends_on"] for g in ofuda["obligations"])
            or ofuda["summary"] != dict(assumed=0, open=0, proved=16, total=16)
            or toolchain["saniwa_profile"] != identity.PROFILE_4
            or len(files) != 16 or files != {p.name for p in evidence.iterdir()}):
        raise ValueError(f"changed Index{k} release")
    lock = tomllib.loads((saved / "Kamotsu.lock").read_text())
    entries = sorted([dict(id=g["id"], goal=g["digest"], proof="portfolio/linear-elimination/4")
                      for g in goals], key=lambda g: g["id"])
    expected_tool = {key: toolchain[key] for key in ("build", "prelude", "proof_library",
                                                     "portfolio", "ukehi_rules", "saniwa_profile", "kernel")}
    if lock != dict(lock=1, obligation=entries, toolchain=dict(expected_tool, makoto="0.1.0")):
        raise ValueError(f"wrong Index{k} lock")
    inventory = {"definitions": definitions, "statements": [(g["id"], g["statement"]) for g in goals]}
    n = identity.check(ofuda, inventory, lambda key: (evidence / key).read_bytes())
    if n != 16:
        raise ValueError("wrong number of original obligations")
    return ofuda


def observations(folder, bundle, originals):
    if read(folder / "tools.json") != {"compiler": archive.COMPILER, "harness": HARNESS}:
        raise ValueError("the release and test observer must be the reviewed frozen builds")
    if read(folder / "controls.json") != [expected_control(folder, n) for n in CHANGES]:
        raise ValueError("rejected witnesses or diagnostics differ")
    definitions = (chain.HERE / "Definitions.lean.inc").read_text()
    if sha256(definitions.encode()).hexdigest() != gate.DECLARATIONS:
        raise ValueError("different type declarations")
    series, original, source = originals["Series"]
    expected = json.loads(original)["goals"]
    kernel = None
    cases = {}
    for k in INDICES:
        saved = folder / f"Index{k}"
        root = bundle / f"s1/nested-indices/Index{k}"
        raw = root.with_suffix(".core.json").read_bytes()
        src = root.with_suffix(".mkt").read_bytes()
        info = read(root.with_suffix(".inventory.json"))
        if (src != chain.nested.change(source, indices.MARK, indices.MARK.replace(b"1", str(k).encode()))
                or raw != indices.shifted(series, source, k)
                or set(info) != {"core", "goals", "rules"} or info["rules"] != 2
                or info["core"] != tagged("core", raw)):
            raise ValueError(f"changed Index{k} observations")
        indices.compare(definitions, expected, info, k)
        ofuda = release(saved, k, src, raw, info["goals"], definitions)
        traces = json.loads(gzip.decompress((saved / "observed.json.gz").read_bytes()))
        rows = []
        for i, (g, t, receipt) in enumerate(zip(info["goals"], traces, ofuda["obligations"], strict=True), 1):
            if kernel is None:
                kernel = t["kernel"]
                mixed.core.check_core_pin(canonical(kernel))
            if kernel != t["kernel"]:
                raise ValueError("different embedded native checker")
            data = (saved / "arith.evidence" / identity.file_key(receipt["evidence"])).read_bytes()
            obs = row(i, g, t, ofuda, data, definitions)
            if k and any(obs[key] != cases[0]["rows"][i-1][key] for key in ("matrices", "calls")):
                raise ValueError("signed rows or host calls changed between in-range destinations")
            if k and obs["cert"]["weights"] != cases[0]["rows"][i-1]["cert"]["weights"]:
                raise ValueError("distinct certificate weights need separate kernel proofs")
            rows.append(obs)
        cases[k] = dict(raw=raw, rows=rows, base=ofuda["base"])
    return kernel, cases


# Keep each changed witness under the correct new digest. Build exactly the
# referenced directory, so a stale filename cannot explain rejection.
CHANGES = {"zero-weights": 8, "other-slice": 9, "trailing-space": 12,
           "other-base": 1, "other-id": 12, "missing-preparation": 9}


def edited(folder, name):
    saved = folder / "Index1"
    header = read(saved / "arith.ofuda")
    files = {f.name: f.read_bytes() for f in (saved / "arith.evidence").iterdir()}

    def current(i):
        return header["obligations"][i-1]

    target = current(CHANGES[name])
    old = target["evidence"]
    cert = json.loads(files.pop(identity.file_key(old)))
    if name == "zero-weights":
        cert["weights"] = [[0]*22]
    elif name == "other-slice":
        cert["weights"] = json.loads(files[identity.file_key(current(10)["evidence"])])["weights"]
    elif name == "other-base":
        cert["base"] = read(folder / "Index0/arith.ofuda")["base"]
    elif name == "other-id":
        cert["id"] = current(13)["id"]
    elif name == "missing-preparation":
        del cert["prepared"]
    elif name != "trailing-space":
        raise ValueError("unknown mutation")
    data = canonical(cert) + (b" " if name == "trailing-space" else b"")
    target["evidence"] = tagged("evidence", data)
    files[identity.file_key(target["evidence"])] = data
    if target["evidence"] == old or len(files) != 16:
        raise ValueError("unexpected evidence mutation")
    return target, canonical(header), files


def expected_control(folder, name):
    target, manifest, _ = edited(folder, name)
    goal = target["id"]
    fields = [f"obligations[{goal}].status", "summary.open", "summary.proved"]
    messages = [["K0402", f"makoto-linear/4 did not accept the selected evidence for `{goal}`: rejected"]]
    messages.extend(["O0701", f"Ofuda field `{key}` differs from what was regenerated"] for key in fields)
    return {"name": name, "goal": goal, "evidence": target["evidence"],
            "ofuda": tagged("ofuda", manifest), "exit": 1, "errors": messages}


def controls(work, folder, bundle, tool, env):
    saved = folder / "Index1"
    records = []
    for name in CHANGES:
        stage = work / "controls" / name
        release = stage / "target/release"
        target, manifest, files = edited(folder, name)
        write(stage / "Kamotsu.toml", (chain.nested.HERE / "fixture/Kamotsu.toml").read_bytes())
        write(stage / "Kamotsu.lock", (saved / "Kamotsu.lock").read_bytes())
        write(stage / "src/main.mkt", (bundle / "s1/nested-indices/Index1.mkt").read_bytes())
        write(stage / "src/main.spec.mkt", b"")
        write(release / "arith", (saved / "arith").read_bytes())
        write(release / "arith.ofuda", manifest)
        for key, data in files.items():
            write(release / "arith.evidence" / key, data)
        cmd = [tool, "--message-format", "json", "verify", "--unreviewed",
               "target/release/arith.ofuda", "target/release/arith"]
        result = subprocess.run(cmd, cwd=stage, env=env, capture_output=True)
        events = [json.loads(line) for line in result.stdout.splitlines()]
        failures = [[e["code"], e["message"]] for e in events
                    if e["kind"] == "diagnostic" and e["severity"] == "error"]
        record = {"name": name, "goal": target["id"], "evidence": target["evidence"],
                  "ofuda": tagged("ofuda", manifest), "exit": result.returncode, "errors": failures}
        if record != expected_control(folder, name) or any(e["kind"] == "verify" for e in events):
            raise ValueError(f"wrong rejection for {name}: {record}")
        records.append(record)
        print("Rejected", name, "at", target["id"], "with K0402.", flush=True)
    write(folder / "controls.json", canonical(records))
