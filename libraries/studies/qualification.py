"""Shared checks for an exported local package and its cold locked rebuild."""
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from .configuration import check as configuration
from .configuration.controls import edit, outcomes


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def private_compiler(tool, work):
    """Copy the compiler with the programs that it starts.

    makotoc starts the kamotsu beside it, and kamotsu starts the programs in libexec/makoto beside
    its directory. Without them they refuse to run. An older compiler has no such directory.
    """
    tool = tool.resolve()
    home = work / "compiler"
    (home / "bin").mkdir(parents=True)
    beside = [tool.with_name(name + tool.suffix) for name in ("kamotsu", "makotoc")]
    for program in {tool, *filter(Path.is_file, beside)}:
        Path(shutil.copy2(program, home / "bin")).chmod(0o555)
    programs = tool.parent.parent / "libexec/makoto"
    if programs.is_dir():
        shutil.copytree(programs, home / "libexec/makoto")
    return home / "bin" / tool.name


def snapshot(package):
    release = package / "target/release"
    files = [package / "Kamotsu.lock", *(p for p in release.rglob("*") if p.is_file())]
    return {str(p.relative_to(package)): hashlib.sha256(p.read_bytes()).digest() for p in files}


def check_source_edits(tool, package, env, report, controls):
    """Each edit must reopen exactly its expected goals in an otherwise unchanged item."""
    for module, item, before, after, *suffixes in controls:
        key = f"{module}::{item}"
        original = [r for r in report["obligations"] if r["id"].startswith(key + "#")]
        require(original and all(r["replayed"] for r in original), f"Unproved original item {key}")
        expected = [f"{key}#{suffix}" for suffix in suffixes]
        require(expected and before != after, f"Empty source control for {key}")
        with tempfile.TemporaryDirectory(dir=package.parent) as tmp:
            copy = shutil.copytree(package, Path(tmp) / package.name,
                                   ignore=shutil.ignore_patterns("target", "Kamotsu.lock"))
            path = copy / "src" / (module + ".mkt")
            path.write_text(edit(path.read_text(), item, before, after))
            proc = subprocess.run([tool, "--message-format", "json", "prove", "--native-proofs", "--item", key],
                                  cwd=copy, env=env, text=True, capture_output=True)
        rows = [json.loads(line) for line in proc.stdout.splitlines() if line]
        ids = outcomes(rows, proc.returncode, expected)
        require(ids == [r["id"] for r in original], f"Changed obligation inventory for {key}")
        classes = [r["class"] for r in rows if r["kind"] == "obligation"]
        require(classes == [r["class"] for r in original], f"Changed obligation class for {key}")
        print(f"Changing {before!r} reopened {', '.join(expected)}", flush=True)


def evidence_address(raw):
    return "sha256:" + hashlib.sha256(b"makoto.evidence.v1\0" + raw).hexdigest()


def reject_zero_weights(tool, package, env, goal_id):
    """Readdress a false bounds proof so verification reaches the arithmetic checker."""
    with tempfile.TemporaryDirectory(dir=package.parent) as tmp:
        release = shutil.copytree(package / "target/release", Path(tmp) / "release")
        artifact = release / package.name
        ofuda = artifact.with_suffix(".ofuda")
        evidence = artifact.with_suffix(".evidence")
        certificate = ofuda.read_bytes()
        goals = json.loads(certificate)["obligations"]
        matches = [g for g in goals if g["id"] == goal_id and g["class"] == "bounds"]
        require(len(matches) == 1, f"Missing or duplicate control goal {goal_id}")
        old = matches[0]["evidence"]
        path = evidence / old.removeprefix("sha256:")
        raw = path.read_bytes()
        witness = json.loads(raw)
        require(evidence_address(raw) == old and certificate.count(old.encode()) == 1
                and witness["id"] == goal_id and witness["translation"] == "direct"
                and any(witness["weights"][0]), f"Unexpected witness for {goal_id}")
        witness["weights"][0] = [0] * len(witness["weights"][0])
        changed = json.dumps(witness, sort_keys=True, separators=(",", ":")).encode()
        new = evidence_address(changed)
        path.unlink()
        with (evidence / new.removeprefix("sha256:")).open("xb") as target:
            target.write(changed)
        ofuda.write_bytes(certificate.replace(old.encode(), new.encode()))

        proc = subprocess.run([tool, "--message-format", "json", "verify", "--unreviewed", ofuda, artifact],
                              cwd=package, env=env, text=True, capture_output=True)
        records = [json.loads(line) for line in proc.stdout.splitlines() if line]
        errors = [r for r in records if r.get("code") == "K0402"]
        require(proc.returncode > 0 and len(errors) == 1 and goal_id in errors[0]["message"]
                and any("K0207" in note for note in errors[0]["notes"]),
                f"Expected arithmetic rejection of {goal_id}, got {proc.stdout[-1200:]} {proc.stderr[-300:]}")
        print(f"{goal_id} rejected zero weights with K0207", flush=True)


def check_release(name, coverage, receipt, goals, profile, capabilities):
    """Bind the measured program and its effect budget to the verified release."""
    check_coverage(name, coverage, goals)
    require(receipt["package"]["name"] == coverage["package"] == name
            and receipt["sources"]["tree"] == coverage["source_tree"]
            and receipt["toolchain"]["saniwa_profile"] == coverage["profile"] == profile
            and not receipt["assumptions"],
            f"{name} unexpected package, source tree, profile or assumptions")
    effects = receipt["capabilities"]
    require(effects["granted"] == effects["used"] == capabilities,
            f"{name} unexpected granted or used capabilities")
    obligations = receipt["obligations"]
    require(len({o["id"] for o in obligations}) == len(obligations) == goals
            and all(o["status"] == "proved" and not o["axioms"] for o in obligations)
            and [(o["id"], o["class"], o["goal"]) for o in obligations] ==
                [(o["id"], o["class"], o["goal_digest"]) for o in coverage["obligations"]],
            f"{name} coverage and release differ")


def check_evidence(directory, coverage, receipt):
    """Match each reported proof rule to the certificate accepted by the verifier."""
    require(directory.is_dir() and not directory.is_symlink(), f"Expected a local evidence directory at {directory}")
    files = {"sha256:" + path.name: path for path in directory.iterdir()}
    require(files.keys() == {o["evidence"] for o in receipt["obligations"]},
            f"Unexpected evidence inventory in {directory}")
    translations = Counter()
    for row, goal in zip(coverage["obligations"], receipt["obligations"], strict=True):
        path = files[goal["evidence"]]
        require(path.is_file() and not path.is_symlink(), f"Expected a regular certificate at {path}")
        raw = path.read_bytes()
        require(evidence_address(raw) == goal["evidence"], f"Wrong evidence digest for {goal['id']}")
        cert = json.loads(raw)
        # Special rules can have their own profile under the package profile.
        require(cert["base"] == receipt["base"] == coverage["base"]
                and cert["id"] == row["id"] == goal["id"]
                and cert["goal"] == row["goal_digest"] == goal["goal"]
                and cert["profile"] == row["evidence_profile"] and cert["translation"] == row["translation"],
                f"Coverage and certificate differ for {goal['id']}")
        translations[cert["translation"]] += 1
    counts = coverage["translation_counts"]
    require(counts == dict(translations) and all(type(n) is int for n in counts.values())
            and coverage["open_reasons"] == {}, f"Inconsistent proof counts in {directory}")


def check_coverage(name, coverage, goals):
    rows = coverage["obligations"]
    require(coverage["package"] == name and all(type(coverage[k]) is int for k in ("total", "replayed", "open"))
            and len({o["id"] for o in rows}) == len(rows)
            and len(rows) == coverage["total"] == coverage["replayed"] == goals
            and coverage["open"] == 0
            and not coverage["definition_admission_error"] and not coverage["unadmitted_definitions"]
            and all(o["replayed"] is True and o["open_reason"] is None for o in rows),
            f"{name} incomplete proof coverage")


def isolated_env(work):
    env = dict(os.environ, HOME=str(work), ELAN_HOME=str(work / "absent-elan"),
               PATH="/usr/bin:/bin:/usr/sbin:/sbin", KAMOTSU_EVIDENCE_CACHE="off",
               RUST_MIN_STACK="16777216")
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "ELAN_TOOLCHAIN"):
        env.pop(key, None)
    for command in ("lean", "elan"):
        require(not shutil.which(command, path=env["PATH"]), f"{command} visible during replay")
    return env


def qualify_export(tool, package, env, *, goals, cases, profile, capabilities, native, sanitize,
                   world=None, policy=None, case_counts=None, review_file=None):
    name, export = package.name, package.parent

    def run(*args):
        current = env
        if args[0] in ("verify", "proof-coverage"):
            current = dict(env, KAMOTSU_EVIDENCE_CACHE="off")
        proc = subprocess.run([tool, "--message-format", "json", *args], cwd=package, env=current,
                              capture_output=True, text=True)
        require(proc.returncode == 0, f"{name} {args}\n{proc.stdout[-1800:]}\n{proc.stderr[-600:]}")
        return [json.loads(line) for line in proc.stdout.splitlines() if line]

    checked = [row for row in run("check") if row["kind"] == "check"]
    require(len(checked) == 1 and checked[0]["package"] == name, f"Missing check record for {name}")
    if review_file is not None:
        review = [row for row in run("review", "--write", review_file) if row["kind"] == "review"]
        data = review_file.read_bytes()
        digest = "sha256:" + hashlib.sha256(b"makoto.review.v1\0" + data).hexdigest()
        require(len(review) == 1 and review[0]["subject"] == json.loads(data)
                and review[0]["digest"] == checked[0]["review_digest"] == digest,
                f"{name} review payload differs from the checked program")
    flags = ["--world", world] if world else []
    modes = ["interpreter"]
    if native:
        flags.append("--native")
        modes.append("native")
    if sanitize:
        flags.append("--sanitize")
        modes.extend(["asan", "tsan"])
    results = run("test", *flags)
    reference = None
    for mode in modes:
        records = [r for r in results if r["kind"] in ("test", "example") and r["mode"] == mode]
        names = {(r["kind"], r["name"]) for r in records}
        require(len(names) == len(records) == cases and (reference is None or reference == names),
                f"{name} {mode} expected {cases} distinct matching cases, got {len(names)}")
        if case_counts is not None:
            counts = Counter(r["kind"] for r in records)
            require((counts["test"], counts["example"]) == case_counts,
                    f"{name} {mode} expected {case_counts} tests and examples, got {counts}")
        require(all(r["passed"] and not r.get("skipped") for r in records), f"{name} {mode} incomplete")
        reference = names

    if native and name in ("iroha_observer_store", "tungstenite"):
        run("--package", "conformance", "build")
        subprocess.run([sys.executable, "-E", "-B", "conformance/check.py"], cwd=package, env=env, check=True)

    report = export / "coverage.json"
    run("proof-coverage", "--report", report)
    coverage = json.loads(report.read_bytes())
    check_coverage(name, coverage, goals)
    if name == configuration.ROOT:
        configuration.compare(configuration.summary(coverage),
                              json.loads((configuration.HERE / "expected.json").read_bytes()),
                              require_complete=True)
    run("build", "--release", "--unreviewed")
    artifact = package / "target/release" / name
    ofuda = artifact.with_suffix(".ofuda")
    if policy is None:
        policy = package / ("conformance/Kotowari.toml" if name == "getrandom" else "Kotowari.toml")
    else:
        require(policy.is_file(), f"{name} missing verification policy {policy}")

    def verify():
        flags = ["--policy", policy] if policy.is_file() else []
        verified = run("verify", "--unreviewed", *flags, ofuda, artifact)
        require(any(r["kind"] == "verify" and r["outcome"] == "accepted" for r in verified),
                f"{name} independent verifier did not accept")

    verify()
    receipt = json.loads(ofuda.read_bytes())
    require(checked[0]["sources"] == receipt["sources"]["tree"] and checked[0]["core"] == receipt["core"],
            f"{name} release differs from the checked sources or Core")
    check_release(name, coverage, receipt, goals, profile, capabilities)
    check_evidence(artifact.with_suffix(".evidence"), coverage, receipt)
    before = snapshot(package)
    (package / "target").rename(export / "first")
    run("build", "--release", "--locked", "--unreviewed")
    require(snapshot(package) == before, f"{name} locked rebuild changed the lock or release files")
    verify()
    print(f"{name} passed {cases} cases in {', '.join(modes)}, verified {goals} obligations "
          f"and reproduced {len(before)} files", flush=True)
    return coverage
