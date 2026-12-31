"""Release and independently verify Windows crypto fixtures, then rebuild locked."""

import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from stage import inventory, tool as tool_digest

ROOT = Path(__file__).resolve().parents[2]
REVIEWS = ROOT / "scripts/windows-reviews"
RECIPES = {
    "aarch64-pc-windows-msvc": "cc-windows-arm64/3",
    "x86_64-pc-windows-msvc": "cc-windows-x86_64/3",
}


def require(condition, detail):
    if not condition:
        raise RuntimeError(detail)


def host(script, *args):
    """Run one shell host of the Windows audits and return its output."""
    script = ROOT / "formal/native/windows" / script
    result = subprocess.run(["sh", *(a.as_posix() if isinstance(a, Path) else a for a in (script, *args))],
                            capture_output=True)
    require(result.returncode == 0, result.stderr.decode("utf-8", "replace").strip())
    return result.stdout


def bundle(*args):
    """Read the release table or export an archive."""
    return host("release_bundle.sh", *args)


def run_checker(package, args, inputs=(), trailing=()):
    """Give one Makoto checker private copies of the inputs and return its answer."""
    with tempfile.TemporaryDirectory(prefix="windows-inputs-") as temp:
        paths = [Path(temp) / str(i) for i in range(len(inputs))]
        for path, data in zip(paths, inputs):
            path.write_bytes(data)
        answer = host("checker.sh", package, *args, *paths, *trailing)
    require(answer, f"no answer from {package}")
    return answer


def reject_false_contracts(tool, package, env):
    """Each incorrect body must reopen the intended postcondition under the original specification."""
    controls = {
        "tls": [
            ("if n == -2 { return 0; }", "if n <= 0 { return 0; }", "credential_size", 2),
            ("> capacity { return -22; }", "> capacity { return 0; }", "credential_size", 3),
        ],
        "crypto": [
            ("    os_bls_sign", "    if out.len() < 96 { return 96; }\n    os_bls_sign", "sign_prefix", 2),
            ("    os_bls_sign", "    if out.len() > 96 { out[96] = 0; }\n    os_bls_sign", "sign_prefix", 4),
        ],
    }
    for i, (old, new, item, clause) in enumerate(controls[package.name]):
        altered = package.parent / f"control-{i}" / package.name
        shutil.copytree(package, altered, ignore=shutil.ignore_patterns("target", "Kamotsu.lock"))
        source = altered / "src/main.mkt"
        body = source.read_bytes()
        require(body.count(old.encode()) == 1, "mutation site changed")
        source.write_bytes(body.replace(old.encode(), new.encode()))
        result = subprocess.run([tool, "--message-format", "json", "prove", "--native-proofs"],
                                cwd=altered, env=env, capture_output=True, timeout=600, input=b"")
        require(result.returncode == 1 and any(
            event.get("code") == "K0201" and f"main::{item}#" in event["message"]
            and f".postcondition.{clause}`" in event["message"]
            for event in map(json.loads, result.stdout.splitlines())), (item, clause, result.stdout[-1000:]))


def build(tool, directory, arch, name, export=None):
    package = directory / name
    shutil.copytree(Path(__file__).resolve().parent / name, package,
                    ignore=shutil.ignore_patterns("target", "Kamotsu.lock"))
    env = {**os.environ, "PATH": str(directory / "empty"), "KAMOTSU_EVIDENCE_CACHE": "off"}
    reject_false_contracts(tool, package, env)

    def run(*args, refusal=None):
        result = subprocess.run([tool, "--message-format", "json", "--package", package, *args],
                                cwd=package, env=env, capture_output=True, timeout=600, input=b"")
        detail = (args, result.returncode, result.stdout[-2000:], result.stderr[-2000:])
        require(result.returncode == (1 if refusal else 0), detail)
        records = list(map(json.loads, result.stdout.splitlines()))
        if refusal:
            require(any(record.get("code") == refusal for record in records), detail)
            return
        return {record["kind"]: record for record in records}

    run("build", "--release", refusal="O0915")
    require(not (package / "target/release").exists(), "unsigned release was published")
    policy = REVIEWS / "policies" / (name + ".toml")
    approvals = json.loads((REVIEWS / "provider-signatures.json").read_bytes())
    record = approvals["approvals"][name]
    pin = "sha256:" + record["digest"]
    subject = directory / "subject.json"
    run("review", "--write", subject, "--expect-review", pin)
    reviews = directory / "reviews"
    reviews.mkdir()
    signature = reviews / (approvals["reviewer"] + ".sig")
    signature.write_bytes(bytes.fromhex(record["signature"]))
    signed = ["--policy", policy, "--reviews", reviews, "--expect-review", pin]

    def approved(kind, *args):
        events = run(*args, *signed)
        verdict = events["review-verified"]
        require(events[kind]["reviewed"] is True and verdict["digest"] == pin
                and verdict["required"] == len(verdict["reviewers"]) == 1, verdict)
        return events[kind]
    plan_file = directory / "plan.json"
    run("plan", "--release", "--for", "release", "--emit", plan_file)
    plan = json.loads(plan_file.read_bytes())
    package_plan, = plan["packages"]
    provider, = plan["native"]["host_libraries"]
    prefix = Path(os.environ["MAKOTO_WINDOWS_CRYPTO"])
    lock = (prefix / "provider.lock").read_bytes()
    require(provider["name"] == "windows-static-crypto/1" and provider["headers"] == tool_digest(lock)
            and lock == inventory(plan["recipe"][1].split("-")[0], prefix), "provider lock mismatch")
    for flag in ("--native-proofs", "--locked"):
        release = approved("release", "build", "--release", flag)
        generation = package / "target/releases" / release["ofuda"].removeprefix("sha256:")
        binary, ofuda = generation / f"{name}.exe", generation / f"{name}.ofuda"
        manifest = json.loads(ofuda.read_bytes())
        count = release["obligations"]
        require(manifest["assumptions"] == [] and count == json.loads(bundle("counts"))[name] and manifest["summary"] ==
                dict(total=count, proved=count, open=0, assumed=0), manifest["summary"])
        require(package_plan["name"] == name and manifest["package_policy"] ==
                dict(verdict="pass", digest=package_plan["policy"]), manifest["package_policy"])
        runtime, crypto = manifest["runtime"]["components"]
        require(runtime["id"] == "windows-host-runtime/1" and crypto ==
                dict(id=provider["name"], digest=provider["headers"]), (runtime, crypto))
        codegen = manifest["codegen"]
        target = codegen["target"]
        require(plan["recipe"] == [RECIPES[target], target]
                and codegen["recipe"] == dict(id=RECIPES[target], digest=plan["native"]["recipe"])
                and codegen["reproducible"] is True, codegen)
        if arch:
            require(target == f"{arch}-pc-windows-msvc", target)
        verdict = approved("verify", "verify", ofuda, binary)
        require(verdict["outcome"] == "accepted"
                and verdict["artifact"] == release["artifact"] and verdict["ofuda"] == release["ofuda"], verdict)
        files = {p.relative_to(generation): p.read_bytes() for p in generation.rglob("*") if p.is_file()}
        snapshot = files, (package / "Kamotsu.lock").read_bytes(), (package / "target/release").read_bytes()
        if flag == "--native-proofs":
            baseline = snapshot
            run("verify", "--policy", "Kotowari.toml", ofuda, binary, refusal="O0915")
            changed = directory / "changed.exe"
            changed.write_bytes(binary.read_bytes() + b"!")
            run("verify", ofuda, changed, *signed, refusal="K0403")
            signature.write_bytes(bytes(64))
            run("verify", ofuda, binary, *signed, refusal="O0915")
            signature.write_bytes(bytes.fromhex(record["signature"]))
            (package / "target").rename(package / "first-build")
        else:
            require(snapshot == baseline, f"locked {name} release changed")
    if export:
        record = directory / "verdict.json"
        record.write_text(json.dumps(verdict), encoding="ascii")
        inventory_file = directory / "provider.lock"
        inventory_file.write_bytes(lock)
        bundle("export", export, package, generation, record, "--subject", subject, "--signatures", reviews,
               "--provider", inventory_file)
    print(f'{manifest["codegen"]["recipe"]["id"]} verified and reproduced {release["obligations"]} signed {name} goals')
    return binary
