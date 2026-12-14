"""Shared checks for an exported local package and its cold locked rebuild."""
import hashlib
import json
import os
import shutil
import subprocess
import sys

from .configuration import check as configuration


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def snapshot(package):
    release = package / "target/release"
    files = [package / "Kamotsu.lock", *(p for p in release.rglob("*") if p.is_file())]
    return {str(p.relative_to(package)): hashlib.sha256(p.read_bytes()).digest() for p in files}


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


def check_coverage(name, coverage, goals):
    rows = coverage["obligations"]
    require(coverage["package"] == name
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


def qualify_export(tool, package, env, *, goals, cases, profile, capabilities, native, sanitize):
    name, export = package.name, package.parent

    def run(*args):
        proc = subprocess.run([tool, "--message-format", "json", *args], cwd=package, env=env,
                              capture_output=True, text=True)
        require(proc.returncode == 0, f"{name} {args}\n{proc.stdout[-1800:]}\n{proc.stderr[-600:]}")
        return [json.loads(line) for line in proc.stdout.splitlines() if line]

    run("check")
    flags = ["--world", "conformance/world.json"] if name in ("getrandom", "tungstenite") else []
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
                f"{name} {mode} expected {cases} cases, got {names}")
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
    policy = package / ("conformance/Kotowari.toml" if name == "getrandom" else "Kotowari.toml")
    flags = ["--policy", policy] if policy.is_file() else []
    verified = run("verify", "--unreviewed", *flags, ofuda, artifact)
    require(any(r["kind"] == "verify" and r["outcome"] == "accepted" for r in verified),
            f"{name} independent verifier did not accept")
    check_release(name, coverage, json.loads(ofuda.read_bytes()), goals, profile, capabilities)
    before = snapshot(package)
    (package / "target").rename(export / "first")
    run("build", "--release", "--locked", "--unreviewed")
    require(snapshot(package) == before, f"{name} locked rebuild changed the lock or release files")
    print(f"{name} passed {cases} cases in {', '.join(modes)}, verified {goals} obligations "
          f"and reproduced {len(before)} files", flush=True)
    return coverage
