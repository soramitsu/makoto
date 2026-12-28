#!/usr/bin/env python3
"""Link every released destination in the nested-loan family to its 16 native certificates."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from contextlib import redirect_stdout
from hashlib import sha256
import gzip
import json
import os
from pathlib import Path
import subprocess
import sys
import tomllib
from tempfile import TemporaryDirectory

import borrow_chain as chain

sys.path.insert(0, str(chain.HERE.parent.parent / "NativeProof"))
import field_slice_receipt as field
from field_slice_receipt import mixed, identity

OBSERVATIONS = json.loads((Path(__file__).parent / "observer/observations.json").read_bytes())
HARNESS = OBSERVATIONS["harness"]
OFUDA = tuple(OBSERVATIONS["ofuda"])
CHANGES = dict(OBSERVATIONS["changes"])
SLOTS = dict(enumerate(OBSERVATIONS["receipts"], 1))
SLICES = {i for i, s in SLOTS.items() if s.get("prepared")}
SIMPLIFIED = {i for i, s in SLOTS.items() if "columns" in s and s["shape"][1] == 1}
INDICES = range(6)
tagged, canonical = identity.tagged, identity.canonical


def sha(path):
    return sha256(path.read_bytes()).hexdigest()


def write(path, raw):
    path.parent.mkdir(exist_ok=True, parents=True)
    with path.open("xb") as out:
        out.write(raw)


def verified_event(stage, tool, env, *args):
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
            report.append(verified_event(stage, tool, env, "build", "--release", "--unreviewed", *flags))
            report.append(verified_event(stage, tool, env, "verify", "--unreviewed",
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


def read(path):
    raw = path.read_bytes()
    data = json.loads(raw)
    if raw != canonical(data):
        raise ValueError(f"noncanonical bytes for {path.name}")
    return data


def inspect(mode, packet, payload=b""):
    try:
        return chain.nested.native("observe", mode, canonical(packet), payload)
    except subprocess.CalledProcessError as exc:
        raise ValueError(f"unexpected certificate {mode}") from exc


def row(i, goal, trace, ofuda, data, definitions):
    if i not in SLOTS:
        raise ValueError(f"unreviewed receipt {i}")
    observed = {key: trace[key] for key in ("goal", "id", "digest", "definitions", "statement",
                                             "expected", "selector", "branches", "calls", "dags", "weights")}
    inspect("row", dict(goal=goal, slot=SLOTS[i], base=ofuda["base"], definitions=definitions,
                        trace=observed), data)

    # The independent field-slice audit checks its prepared DAG and the
    # independent signed-matrix encoder reconstructs every host invocation.
    cert = json.loads(data)
    if i in SLICES:
        matrices, _ = field.observe(trace, goal, ofuda, data, definitions, i-9)
    else:
        matrices = [[[mixed.dag.integer(x) for x in r] for r in b] for b in trace["branches"]]
    for m, ws, call in zip(matrices, cert["weights"], trace["calls"], strict=True):
        if mixed.core.matrix(m, ws)[0] != call:
            raise ValueError(f"host call differs from signed matrix or weights at {i}")
    return dict(goal=goal, data=data, cert=cert, matrices=matrices, calls=trace["calls"])


def release(saved, k, src, raw, goals, definitions):
    ofuda = read(saved / "arith.ofuda")
    evidence = saved / "arith.evidence"
    packet = dict(manifest=ofuda, expected="sha256:" + OFUDA[k],
                  verification=read(saved / "verification.json"),
                  lock=tomllib.loads((saved / "Kamotsu.lock").read_text()),
                  package=(chain.nested.HERE / "fixture/Kamotsu.toml").read_bytes().decode(),
                  module=src.decode(), core=raw.decode(), files=sorted(p.name for p in evidence.iterdir()),
                  goals=[dict(id=g["id"], digest=g["digest"]) for g in goals])
    inspect("release", packet, (saved / "arith").read_bytes())
    inventory = {"definitions": definitions, "statements": [(g["id"], g["statement"]) for g in goals]}
    n = identity.check(ofuda, inventory, lambda key: (evidence / key).read_bytes())
    if n != 16:
        raise ValueError("wrong number of original obligations")
    return ofuda


def observations(folder, bundle, originals):
    if read(folder / "tools.json") != {"compiler": chain.COMPILER, "harness": HARNESS}:
        raise ValueError("the release and test observer must be the reviewed frozen builds")
    if read(folder / "controls.json") != [expected_control(folder, n) for n in CHANGES]:
        raise ValueError("rejected witnesses or diagnostics differ")
    definitions = (chain.HERE / "Definitions.lean.inc").read_text()
    if sha256(definitions.encode()).hexdigest() != chain.nested.PLAN["definitions"]:
        raise ValueError("different type declarations")
    kernel = None
    cases = {}
    for k in INDICES:
        saved = folder / f"Index{k}"
        root = bundle / f"s1/nested-indices/Index{k}"
        raw = root.with_suffix(".core.json").read_bytes()
        src = root.with_suffix(".mkt").read_bytes()
        info = read(root.with_suffix(".inventory.json"))
        if src != chain.nested.source_for(k):
            raise ValueError(f"changed Index{k} source")
        chain.check_index(originals["Series"], k, raw, canonical(info))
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


def edit(folder, name):
    saved = folder / "Index1"
    files = {p.name: p.read_bytes() for p in (saved / "arith.evidence").iterdir()}
    packet = dict(name=name, position=CHANGES[name], header=read(saved / "arith.ofuda"),
                  base=read(folder / "Index0/arith.ofuda")["base"],
                  certificates={"sha256:" + key: json.loads(data) for key, data in files.items()})
    output = json.loads(inspect("edit", packet))
    files.pop(identity.file_key(output["old"]))
    files[identity.file_key(output["control"]["evidence"])] = output["data"].encode()
    return output["control"], canonical(output["header"]), files


def expected_control(folder, name):
    return edit(folder, name)[0]


def controls(work, folder, bundle, tool, env):
    saved = folder / "Index1"
    records = []
    for name in CHANGES:
        stage = work / "controls" / name
        release = stage / "target/release"
        expected, manifest, files = edit(folder, name)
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
        record = {"name": name, "goal": expected["goal"], "evidence": expected["evidence"],
                  "ofuda": tagged("ofuda", manifest), "exit": result.returncode, "errors": failures}
        if record != expected or any(e["kind"] == "verify" for e in events):
            raise ValueError(f"wrong rejection for {name}: {record}")
        records.append(record)
        print("Rejected", name, "at", expected["goal"], "with K0402.", flush=True)
    write(folder / "controls.json", canonical(records))


NS = "Makoto.S1.Loans.Nested.Borrow.Sequence.Certificates"
ARR = mixed.dag.arr
PLAN = json.loads((chain.nested.OBSERVER / "certificates.json").read_bytes())
LEAVES = PLAN["leaves"]
TEMPLATES = ("Header", "Kernel", "Core", "Index", "Receipt", "Run", "Signed")
CONFIG = canonical(dict(PLAN, templates={key: (chain.nested.TEMPLATES / f"cert{key}.lean.in").read_text()
                                              for key in TEMPLATES}))


def render(mode, data):
    raw = data if isinstance(data, bytes) else canonical(data)
    return chain.nested.native("cert", mode, CONFIG, raw).decode()


# The rebase replay uses the same expected identities and route spelling.
def expected(row):
    return render("expected", dict(goal=row["goal"], cert=row["cert"]))


def replay(i, k, key, file):
    if (key, file) != (f"identities.g{i}", f"files.g{i}"):
        raise ValueError("changed certificate references")
    return render("replay", [i, k])


HAND = ("BorrowCertReplay", "BorrowCertRows", "BorrowCertJudgment", "BorrowCertReuse",
        "BorrowCertControls", "BorrowCertFamily")


def extension(kernel, cases):
    if list(cases) != list(range(6)):
        raise ValueError("expected six ordered in-range releases")
    bodies, ids = mixed.core.declaration(kernel["fns"])
    data = dict(header=mixed.CORE_HEADER, bodies=bodies, ids=ids)
    sources = {"BorrowCertKernel": render("kernel", data)}
    for name in HAND:
        sources[name] = (chain.HERE / f"{name}.lean").read_text()
    common = cases[0]["rows"]
    rows = [dict(cert=row["cert"], calls=row["calls"], matrices=row["matrices"]) for row in common]
    for group in range(4):
        sources[f"BorrowCertRun{group}"] = render("runs", dict(group=group, rows=rows))
    projected = field.projected(common[8]["goal"]["hyps"])
    sources["BorrowCertSigned"] = render("signed", dict(group=0, rows=rows, projected=projected))
    for k, case in cases.items():
        body = chain.observed(f"Index{k}", case["raw"])
        sources[f"BorrowCertCore{k}"] = render("core", body.encode())
        receipts = [dict(goal=row["goal"], cert=row["cert"], data=row["data"].hex()) for row in case["rows"]]
        sources[f"BorrowCertIndex{k}"] = render("index", dict(index=k, base=case["base"], rows=receipts))
    conclusions = json.loads(render("audit", {}))
    names = conclusions["names"]
    if len(names) != len(set(names)):
        raise ValueError("duplicate conclusion")
    sources["BorrowCertAudit"] = conclusions["audit"]
    return sources, names


IDENTITY = NS + ".Identity.linked"


def identity_modules():
    return {
        "CoreVCNativeSHA": (chain.nested.HERE / "CoreVCNativeSHA.lean").read_text(),
        "BorrowCertIdentity": (chain.HERE / "BorrowCertIdentity.lean").read_text(),
        "BorrowCertIdentityCheck": (chain.HERE / "BorrowCertIdentityCheck.lean").read_text(),
        "BorrowCertIdentityAudit": "import AxiomCheck\nimport BorrowCertIdentity\n"
                                   + f"run_cmd checkNativeProofAxioms ``{IDENTITY}\n",
    }


LEAN = chain.check.LEAN
IMPORTS = ("BorrowIndexLinks", "AxiomCheck", "audit.NativeProof.FieldSliceReceipt",
           "audit.NativeProof.EvidenceRoundtrip", "audit.NativeProof.RuntimeTrace")


def file(name):
    return name.replace(".", "/") + ".lean"


def reader(mode, data, log=b""):
    try:
        return chain.nested.native("replay", mode, canonical(data), log)
    except subprocess.CalledProcessError as e:
        raise ValueError(f"certificate replay rejected the {mode} inputs") from e


def closure(inputs):
    gate = chain.BATCHES["gate"]
    files = {name: str(chain.HERE / file(name)) for name in gate.MODULES}
    files.update({name: str(chain.nested.HERE / file(name)) for name in chain.BASE})
    files.update({name: str(chain.check.SUPPORT[name]) for name in chain.SUPPORT})
    plan = dict(root=str(LEAN), roots=IMPORTS, files=files, generated=gate.generate(inputs))
    return dict(json.loads(reader("closure", plan)))


def groups(stages):
    return [[name, i, text] for i, stage in enumerate(stages) for name, text in stage.items()]


def validate_log(path, sources):
    reader("check", groups([sources]), path)


def digest(text):
    return sha256(text.encode()).hexdigest()


def check(directory, sources, jobs):
    if jobs not in (1, 2):
        raise ValueError("use one or two single-threaded Lean jobs")
    env = dict(os.environ, LEAN_PATH=str(directory.resolve()), LEAN_NUM_THREADS="1")
    for name, source in sources.items():
        dest = directory / file(name)
        dest.parent.mkdir(parents=True, exist_ok=True)
        with dest.open("x", encoding="utf-8") as stream:
            stream.write(source)
    waves = json.loads(reader("waves", groups([sources])))

    def replay(name):
        path = file(name)
        flags = ["-DwarningAsError=true", "-s", "131072", "-j", "1"]
        if name not in chain.SUPPORT and not name.startswith(("Makoto.", "audit.NativeProof.")):
            flags.append("-DautoImplicit=false")
        print("Checking", name, flush=True)
        subprocess.run(["lean", *flags, "-o", path[:-5] + ".olean", path],
                       cwd=directory, env=env, check=True)
        subprocess.run(["leanchecker", name], cwd=directory, env=env, check=True)
        if (directory / path).read_text() != sources[name]:
            raise ValueError(f"Lean source changed during elaboration of {name}")

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for ready in waves:
            list(pool.map(replay, ready))
    print("Replayed", len(sources), "Lean modules.", flush=True)


def qualify(bundle, folder):
    mode = argparse.Namespace(bundle=bundle, dispatch=None, kamotsu=None, save=None)
    inputs = chain.collect(None, mode, chain.BATCHES["gate"])
    kernel, cases = observations(folder / "observed", bundle, inputs)
    support = closure(inputs)
    generated, names = extension(kernel, cases)
    if set(support) & set(generated):
        raise ValueError("duplicate Lean module")
    return kernel, cases, support, generated, identity_modules(), names + [IDENTITY]


def vm_output():
    return "".join(f"Index{k} sha256:{key} matched 16 statements, 16 files and five controls.\n"
                   for k, key in enumerate(OFUDA))


def vm(tree, bundle, folder, save):
    args = ["lean", "-j", "1", "-DwarningAsError=true", "-DautoImplicit=false",
            "-s", "131072", "--run", "BorrowCertIdentityCheck.lean",
            bundle, folder / "observed", identity.PRELUDE, chain.HERE / "Definitions.lean.inc",
            *("sha256:" + key for key in OFUDA)]
    actual = subprocess.check_output(args, cwd=tree, text=True,
        env=dict(os.environ, LEAN_PATH=str(tree.resolve()), LEAN_NUM_THREADS="1"))
    if actual != vm_output():
        raise ValueError("unexpected independent Lean digest check output")
    if save:
        write(folder / "identity-vm.log", actual.encode())


def manifest(bundle, folder, kernel, cases, support, extension, digest_modules, names):
    validate_log(folder / "support.log", support)
    validate_log(folder / "certificates.log", extension)
    validate_log(folder / "digests.log", digest_modules)
    if (folder / "identity-vm.log").read_text() != vm_output():
        raise ValueError("incomplete Lean VM checks")
    if not (folder / "version.log").read_text().startswith("Lean (version 4.30.0,"):
        raise ValueError("expected Lean 4.30.0")
    table = []
    totals = Counter()
    for k, case in cases.items():
        records = []
        root = bundle / f"s1/nested-indices/Index{k}"
        for i, row in enumerate(case["rows"], 1):
            g = row["goal"]
            cert = row["cert"]
            ms = row["matrices"]
            calls = row["calls"]
            category = ("field-slice" if cert.get("prepared") else
                        "direct-simplified" if i in SIMPLIFIED else
                        cert["translation"])
            totals[category] += 1
            totals["files"] += 1
            totals["branches"] += len(ms)
            totals["rows"] += sum(len(m) for m in ms)
            totals["active_rows"] += sum(len(c["weights"]) for c in calls)
            records.append({"position": i, "id": g["id"], "profile": cert["profile"],
                            "goal": g["digest"], "selector": cert["translation"],
                            "evidence": tagged("evidence", row["data"]),
                            "bytes": len(row["data"]), "kernel_calls": len(calls),
                            "rows": [len(m) for m in ms], "columns": len(ms[0][0]),
                            "signed": sha256(canonical(ms)).hexdigest(),
                            "host": sha256(canonical(calls)).hexdigest()})
        table.append({"index": k, "source": sha(root.with_suffix(".mkt")),
                      "core": tagged("core", case["raw"]),
                      "inventory": sha(root.with_suffix(".inventory.json")),
                      "ofuda": "sha256:" + OFUDA[k], "base": case["base"], "receipts": records})
    files = {str(p.relative_to(folder)): sha(p) for p in sorted(folder.rglob("*"))
             if p.is_file() and p != folder / "report.json"}
    return {"tools": read(folder / "observed/tools.json"),
            "kernel": tagged("core", canonical(kernel)),
            "modules": {file(n): digest(body) for n, body in (support | extension | digest_modules).items()},
            "conclusions": names, "totals": dict(totals), "indices": table, "files": files}


def rebuild(tree, bundle, folder, support, extension, digest_modules, jobs, save=None):
    version = subprocess.check_output(["lean", "--version"])
    if not version.startswith(b"Lean (version 4.30.0,"):
        raise ValueError("wrong Lean toolchain")
    if save:
        write(save / "version.log", version)
    for label, sources in (("support", support), ("certificates", extension), ("digests", digest_modules)):
        if save:
            print(f"Replaying {len(sources)} {label} modules", flush=True)
            with (save / (label + ".log")).open("x") as log, redirect_stdout(log):
                check(tree, sources, jobs)
        else:
            check(tree, sources, jobs)
    vm(tree, bundle, folder, save)
    for name, body in (support | extension | digest_modules).items():
        if (tree / file(name)).read_bytes() != body.encode():
            raise ValueError(f"changed Lean source {name}")


def generate_tags(cases):
    """Keep the witness octets in Ofuda order for the independent Makoto hasher."""
    files = [[k, [row["data"].hex() for row in case["rows"]]] for k, case in cases.items()]
    packet = json.loads(chain.nested.native("tag-sources", "evidence", canonical(files),
                                            chain.nested.TEMPLATES / "tagged.lean.in"))
    modules = {"BorrowCertTags": (chain.HERE / "BorrowCertTags.lean").read_text()}
    modules.update(packet["modules"])
    return modules, packet["names"]


def replay_tags(tree, modules, jobs, save):
    if save:
        save.mkdir()
        write(save / "version.log", subprocess.check_output(["lean", "--version"]))
        print(f"Replaying {len(modules)} evidence digest modules", flush=True)
        with (save / "modules.log").open("x") as out, redirect_stdout(out):
            check(tree, modules, jobs)
    else:
        check(tree, modules, jobs)


def tag_report(folder, base, modules, names, save):
    validate_log(folder / "modules.log", modules)
    if not (folder / "version.log").read_text().startswith("Lean (version 4.30.0,"):
        raise ValueError("wrong evidence digest toolchain")
    expected_files = {"version.log", "modules.log"} if save else {"version.log", "modules.log", "report.json"}
    if {path.name for path in folder.iterdir()} != expected_files:
        raise ValueError("unexpected evidence digest files")
    report = json.loads(chain.nested.native("tag-report", "evidence", canonical(base),
                                            canonical(names)))
    report.update(modules={file(n): digest(text) for n, text in modules.items()},
                  conclusions=names, files={n: sha(folder / n) for n in ("modules.log", "version.log")})
    raw = (json.dumps(report, sort_keys=True, indent=2) + "\n").encode()
    dest = folder / "report.json"
    if save:
        write(dest, raw)
    elif dest.read_bytes() != raw:
        raise ValueError("altered tagged evidence proofs or release labels")
    print(f"Matched 96 ordered evidence SHA-256 bindings over {report['payload_bytes']} witness bytes, "
          f"{len(modules)} additional modules and {len(names)} audited conclusions.")


def run(args):
    bundle = args.bundle.resolve(strict=True)
    folder = args.save.resolve() if args.save else bundle / "certificate"
    if args.save:
        if not args.kamotsu or not args.harness:
            raise ValueError("--save needs both frozen executables")
        tool, harness = (p.resolve(strict=True) for p in (args.kamotsu, args.harness))
        if sha(tool) != chain.COMPILER or sha(harness) != HARNESS:
            raise ValueError("this rehearsal requires the two matching archived binaries")
        folder.mkdir()
        with TemporaryDirectory(prefix="makoto-issue-") as work:
            collect(Path(work), folder / "observed", bundle, tool, harness)
    result = qualify(bundle, folder)
    _, cases, support, extension, digest_modules, names = result
    tag_folder = args.save_tags.resolve() if args.save_tags else bundle / "certificate-tags"
    tagged = args.save_tags or (not args.save and tag_folder.exists())
    if tagged:
        tag_sources, tag_names = generate_tags(cases)
    checked = args.save or args.save_tags or args.replay
    if checked:
        with TemporaryDirectory(prefix="makoto-issue-lean-") as work:
            rebuild(Path(work), bundle, folder, support, extension, digest_modules,
                    args.jobs, folder if args.save else None)
            if tagged:
                replay_tags(Path(work), tag_sources, args.jobs, tag_folder if args.save_tags else None)
    expected = manifest(bundle, folder, *result)
    raw = (json.dumps(expected, sort_keys=True, indent=2) + "\n").encode()
    if args.save:
        write(folder / "report.json", raw)
    elif (folder / "report.json").read_bytes() != raw:
        raise ValueError("certificate evidence or Lean source and audit list differ from the manifest")
    totals = expected["totals"]
    mode = "Replayed" if checked else "Matched archived"
    print(f"{mode} {len(support)+len(extension)+len(digest_modules)} Lean modules and {len(names)} audited conclusions.")
    print(f"Matched {len(cases)} native releases, {totals['files']} certificates, "
          f"{totals['branches']} kernel calls and {totals['rows']} signed rows.")
    if tagged:
        tag_report(tag_folder, expected, tag_sources, tag_names, bool(args.save_tags))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bundle", type=Path, required=True,
                        help="published nested-loan evidence directory")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--replay", action="store_true", help="rerun Lean and leanchecker from source")
    mode.add_argument("--save", type=Path, help="qualify new releases and proofs in a new directory")
    parser.add_argument("--save-tags", type=Path,
                        help="replay all modules and record the separate tagged evidence proofs")
    parser.add_argument("--kamotsu", type=Path)
    parser.add_argument("--harness", type=Path)
    parser.add_argument("--jobs", type=int, choices=(1, 2), default=1)
    args = parser.parse_args()
    if (args.kamotsu or args.harness) and not args.save:
        parser.error("--kamotsu and --harness apply only to --save")
    run(args)


if __name__ == "__main__":
    main()
