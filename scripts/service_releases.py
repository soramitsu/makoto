"""Exercise native Linux and Windows services releases.

Test-only signing keys are generated in memory, independently of the packages.
This checks the approval protocol, without providing a human endorsement.
"""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from echo_clients import exercise

ROOT = Path(__file__).resolve().parents[1]
PACKAGES = {
    "fees": 151, "split": 394, "router": 101, "amount": 502, "sorted": 907,
    "kvstore": 2031, "gate": 8, "echo": 233,
}
TARGETS = {
    "Linux": {"aarch64": "cc-linux-arm64-musl", "x86_64": "cc-linux-x86_64-musl"},
    "Windows": {"aarch64": "cc-windows-arm64", "x86_64": "cc-windows-x86_64"},
}
KVSTORE_CASES = {
    ("test", "main::put_then_get_returns_the_value"),
    ("test", "main::undo_restores_the_previous_view"),
    ("test", "main::delete_of_an_absent_key_reports_false"),
} | {
    ("example", f"{module}::@example{index}")
    for module, count in (("kvstore", 13), ("collections", 9), ("string", 12))
    for index in range(1, count + 1)
}


def require(ok, message):
    if not ok:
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


def release_files(pkg, name, release):
    """Windows publishes the generation digest in a file. Unix exposes a directory."""
    path = pkg / "target/release"
    if os.name == "nt":
        address = release["ofuda"].removeprefix("sha256:")
        require(re.fullmatch("[0-9a-f]{64}", address) and path.read_bytes() == f"{address}\n".encode(),
                f"{name}: invalid Windows release pointer")
        path = pkg / "target/releases" / address
        require(path.samefile(release["generation"]), f"{name}: inconsistent release generation")
    return path, path / (name + (".exe" if os.name == "nt" else "")), path / (name + ".ofuda")


def snapshot(pkg, generation):
    release = pkg / "target/release"
    return {str(file.relative_to(pkg)): file.read_bytes()
            for file in [pkg / "Kamotsu.lock", release, *generation.rglob("*")] if file.is_file()}


def qualify(tool, system, arch, name, expected, tmp, observer=None):
    from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
    from cryptography.hazmat.primitives.serialization import Encoding, PublicFormat

    package = tmp / name
    runtime = name in {"gate", "echo"}
    source = ROOT / ("crates/kamotsu/tests/fixtures/services_gate" if name == "gate" else "examples/0.2") / name
    recipe = TARGETS[system][arch] + ("/2" if runtime else "/1")
    target = arch + ("-pc-windows-msvc" if system == "Windows" else "-unknown-linux-musl")
    shutil.copytree(source, package, ignore=shutil.ignore_patterns("target", ".git"))
    if name == "echo":
        shutil.copytree(source.parent / "net", tmp / "net", ignore=shutil.ignore_patterns("target", ".git"))
    env = {**os.environ, "ELAN_HOME": str(tmp / "absent"), "PATH": str(tmp / "empty"),
           "KAMOTSU_EVIDENCE_CACHE": "off", "KAMOTSU_JOBS": "2"}
    producer_env = {**env, "KAMOTSU_EVIDENCE_CACHE": str(tmp / (name + "-cache"))}

    def run(*args, refusal=None, raw=False):
        cmd = [tool, *([] if raw else ["--message-format", "json"]), *args]
        # Reuse checked candidates only within this disposable package. Verification
        # and the clean locked rebuild always run with the evidence cache disabled.
        reuse = args[0] in {"check", "test", "prove", "run", "build"} and "--locked" not in args
        r = subprocess.run(cmd, cwd=package, env=producer_env if reuse else env,
                           capture_output=True, input=b"")
        detail = f"{name} {args}: {(r.stdout + r.stderr)[-2000:]!r}"
        require(r.returncode == (1 if refusal else 0), detail)
        if raw:
            return r.stdout
        records = [json.loads(line) for line in r.stdout.splitlines()]
        if refusal:
            require(any(row.get("code") == refusal for row in records), detail)
        if "--native" in args:
            cases = {"interpreter": [], "native": []}
            for row in records:
                if row["kind"] in ("test", "example") and row["mode"] in cases:
                    require(row["passed"] is True and not row.get("skipped"), f"{name}: {row}")
                    cases[row["mode"]].append((row["kind"], row["name"]))
            require(cases["native"] and sorted(cases["native"]) == sorted(cases["interpreter"]),
                    f"{name}: test or example inventory differs between execution modes")
            if name == "kvstore":
                # Agreement alone would miss cases dropped or duplicated in both modes.
                require(sorted(cases["native"]) == sorted(KVSTORE_CASES),
                        f"kvstore: expected three tests and 34 linked examples, got {cases['native']}")
        return {row["kind"]: row for row in records}

    run("check")
    run("test", "--native")
    run("prove", "--native-proofs")
    if not runtime:
        expected_output = run("run", raw=True)
        if name == "kvstore":
            require(expected_output == b"green\n-\ngreen\n", f"kvstore demo: {expected_output!r}")
    elif name == "gate":
        expected_output = b"nonzero\n"
    run("build", "--release", refusal="O0915")
    release = package / "target/release"
    require(not release.exists(), f"{name}: refused build published a release")
    key = Ed25519PrivateKey.generate()
    public = key.public_key().public_bytes(Encoding.Raw, PublicFormat.Raw).hex()
    policy = tmp / (name + ".toml")
    policy.write_text((package / "Kotowari.toml").read_text(encoding="utf-8") +
                      f'\n[specification]\nreviewers = ["ed25519:{public}"]\n', encoding="utf-8")
    payload = tmp / (name + ".json")
    identity = run("review", "--write", payload)["review"]["digest"]
    signatures = tmp / (name + "-approvals")
    signatures.mkdir()
    detached = signatures / (public + ".sig")
    signature = key.sign(payload.read_bytes())
    detached.write_bytes(signature)
    trust = ["--policy", policy, "--reviews", signatures, "--expect-review", identity]

    def approved(records):
        review = records["review-verified"]
        require(review["digest"] == identity and review["required"] == 1
                and review["reviewers"] == ["ed25519:" + public], f"{name}: unexpected review {review}")

    baseline = None
    for mode in ("--native-proofs", "--locked"):
        built = run("build", "--release", mode, *trust)
        approved(built)
        generation, binary, cert = release_files(package, name, built["release"])
        require(built["release"]["reviewed"] and built["release"]["obligations"] == expected, name)
        if mode == "--locked":
            stats = built["witness-cache"]
            require(stats["searches"] == stats["replays"] == expected and
                    stats["cache_hits"] == stats["rejected"] == 0, str(stats))
        receipt = json.loads(cert.read_bytes())
        require(len(receipt["obligations"]) == expected and not receipt["assumptions"]
                and all(not goal["axioms"] for goal in receipt["obligations"]),
                f"{name}: unexpected obligations, assumptions or axioms")
        codegen = receipt["codegen"]
        require(codegen["target"] == target and
                codegen["recipe"]["id"] == recipe and codegen["reproducible"] and
                codegen["evidence_kind"] == "trusted-native-rebuild", str(codegen))
        require(receipt["toolchain"]["saniwa_profile"] == "makoto-linear/4", "wrong proof profile")
        if runtime:
            context = "arm64" if arch == "aarch64" else "x86_64"
            components = [item["id"] for item in receipt["runtime"]["components"]]
            expected_components = (["windows-host-runtime/1"] if system == "Windows" else
                                   [f"context-switch-{context}/1", "host-runtime/2", "mimalloc/3.0.1", "scheduler/1"])
            require(components == expected_components, str(components))
        else:
            require("runtime" not in receipt, f"{name}: unexpected host runtime in {recipe}")
        evidence = run("verify", cert, binary, *trust)
        approved(evidence)
        verified = evidence["verify"]
        require(verified["outcome"] == "accepted" and verified["reviewed"]
                and all(verified[k] == built["release"][k] for k in ("artifact", "ofuda")), str(verified))
        if name == "echo":
            if observer and baseline is None:
                audit_delivery(tool, observer, package, cert)
            exercise(binary, env)
        else:
            native = subprocess.run([binary], cwd=package, env=env, input=b"", check=True,
                                    capture_output=True, timeout=30)
            require(native.stdout == expected_output, f"{name} output differs from the expected bytes")
        if baseline is None:
            run("verify", cert, binary, refusal="O0915")
            detached.write_bytes(bytes([signature[0] ^ 1]) + signature[1:])
            run("verify", cert, binary, *trust, refusal="O0915")
            detached.write_bytes(signature)
            damaged = tmp / (name + ".changed")
            damaged.write_bytes(binary.read_bytes() + b"!")
            run("verify", cert, damaged, *trust, refusal="K0403")
            baseline = snapshot(package, generation)
            shutil.rmtree(package / "target")
        else:
            require(baseline == snapshot(package, generation), f"{name} locked release differs")
    print(f"{recipe} {name} {expected} goals, signed verification and locked rebuild passed", flush=True)
    print(f"  toolchain {receipt['toolchain']['build']}, "
          f"executable sha256:{hashlib.sha256(binary.read_bytes()).hexdigest()}, "
          f"Ofuda sha256:{hashlib.sha256(cert.read_bytes()).hexdigest()}", flush=True)
    return cert


def build_audit(tool, work, name):
    source = ROOT / "formal/lean/audit/NativeProof" / name
    stage = work / name
    shutil.copytree(source / "src", stage / "src")
    shutil.copyfile(source / "Kamotsu.toml", stage / "Kamotsu.toml")
    subprocess.run([tool, "--package", stage, "build"], check=True)
    return stage / "target/debug" / (name + (".exe" if os.name == "nt" else ""))


def audit_delivery(tool, observer, package, cert):
    """Run the native delivery audit on the Core that makotoc emits, without a shell on Windows."""
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        program = work / "echo.json"
        core = subprocess.run([observer.resolve(), "emit-core", package.resolve()],
                              stdout=subprocess.PIPE, check=True).stdout
        # makotoc ends the Core with a line feed. The certificate names the Core without it.
        require(core.endswith(b"}\n"), "makotoc emitted no Core")
        program.write_bytes(core[:-1])
        audit = build_audit(tool, work, "echo_audit")
        subprocess.run([audit, "delivery", program, cert], check=True)


def audit_receipts(tool, work, receipts):
    """Run the native wire audit with the same compiler, including on Windows."""
    source = ROOT / "formal/lean/audit/NativeProof"
    schema = build_audit(tool, work, "evidence_schema")
    reader = build_audit(tool, work, "evidence_wire")
    for mode in ("schema", "coverage"):
        with (work / mode).open("xb") as output:
            subprocess.run([schema, mode, ROOT, source / "evidence_schema"], stdout=output, check=True)
    inputs = [work / "schema", work / "coverage"]
    subprocess.run([reader, "controls", *inputs, source / "evidence_wire/edits.json"], check=True)
    for cert in receipts:
        subprocess.run([reader, "archive", *inputs, cert, cert.with_suffix(".evidence"), cert.name],
                       check=True)


def check_releases(tool, system, machine, observer, *, package=None):
    selected = PACKAGES if package is None else {package: PACKAGES[package]}
    tool = tool.resolve()
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        receipts = [qualify(tool, system, machine, name, count, work, observer)
                    for name, count in selected.items()]
        audit_receipts(tool, work, receipts)
