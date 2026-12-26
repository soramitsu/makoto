"""Build, verify and execute native 0.2 services releases on Windows."""

import argparse
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tempfile
import time

from echo_clients import exercise

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from formal.native.windows.receipt import digest

GATE = ROOT / "crates/kamotsu/tests/fixtures/services_gate"
TARGETS = {"aarch64": ("cc-windows-arm64/2", 0xAA64), "x86_64": ("cc-windows-x86_64/2", 0x8664)}
PARTIAL = {"gate": ["main::draw", "main::main"], "files": [], "echo": ["main::main"], "host_additions": []}
RUNTIME = {"gate": (0, 128), "files": (1, 128), "echo": (2, 65536), "host_additions": (0, 65536)}
# Only these three services participate in the detached review collection.
FIXTURES = {"gate": 8, "files": 16, "echo": 233}


def pe_machine(image):
    offset, = struct.unpack_from("<I", image, 0x3C)
    assert image[:2] == b"MZ" and image[offset:offset + 4] == b"PE\0\0"
    return struct.unpack_from("<H", image, offset + 4)[0]


def prepare(tmp):
    ignore = shutil.ignore_patterns("target", ".git")
    shutil.copytree(GATE / "gate", tmp / "gate", ignore=ignore)
    for name in ("echo", "net"):
        shutil.copytree(ROOT / "examples/0.2" / name, tmp / name, ignore=ignore)

    # Reuse the checked file window and offset assertions. Exercise the time,
    # argument and environment contracts in the same one-worker executable.
    pkg = tmp / "files"
    (pkg / "src").mkdir(parents=True)
    header = (GATE / "gate/Kamotsu.toml").read_text(encoding="utf-8").split("[capabilities]")[0]
    effects = ["io", "env", "fs", "time", "thread"]
    grants = "".join(f"{effect} = true\n" for effect in effects)
    (pkg / "Kamotsu.toml").write_text(
        header.replace('name = "gate"', 'name = "files"') + "[capabilities]\n" + grants
        + "\n[runtime]\nworkers = 1\ntask_stack_kib = 256\nmax_handles = 128\n", encoding="utf-8")
    (pkg / "Kotowari.toml").write_text(f"[capabilities]\nallow = {json.dumps(effects)}\n", encoding="utf-8")
    source = (GATE / "files.mkt").read_text(encoding="utf-8")
    assert source.count("fn main()") == 1 and source.count("b[1] == 37") == 1
    source = source.replace("fn main()", "fn files()").replace("b[1] == 37", "expected(b[1])")
    (pkg / "src/main.spec.mkt").write_text("""/// Accept only the byte written at offset zero.
pub fn expected(byte: u8) -> bool
    ensures result == (byte == 37);

example expected(37) == true;
example expected(7) != true;
""", encoding="utf-8", newline="\n")
    (pkg / "src/main.mkt").write_text("""pub fn expected(byte: u8) -> bool {
    byte == 37
}

""" + source + """
fn main() -> u8
    uses env, fs, time, io
{
    let mut data: [u8; 4] = [0u8; 4];
    let n = os_arg(1, &mut data);
    assert n <= 4;
    if n != 4 { return 3; }
    print_bytes(&data);
    let size = os_env_get(b"MAKOTO_TEST", &mut data);
    assert size >= -4095;
    if size != 4 { return 4; }
    print_bytes(&data);
    println();
    print_int(os_unix_ms());
    println();
    let before = os_steady_ms();
    let wait = os_sleep_ms(5u32);
    let after = os_steady_ms();
    assert wait <= 0;
    if before < 0 || wait != 0 || after <= before { return 5; }
    files()
}
""", encoding="utf-8")


def host_additions(binary, env):
    with tempfile.TemporaryDirectory(prefix="makoto paths ") as work:
        root = Path(work).resolve()
        regular = root / "雪"
        regular.write_bytes(b"makoto")
        result = subprocess.run([binary, regular, root, "relative"], cwd=root, env=env,
                                capture_output=True, timeout=30, input=b"", check=True)
    rows = result.stdout.decode("ascii").splitlines()
    assert not result.stderr and len(rows) == 18 and rows[0] == "harden -95", result
    for index, expected in enumerate(((None, -20), (-22, None), (-22, -22)), 1):
        start = 1 + (index - 1) * 4
        for mode, status in enumerate(expected, 6):
            arg, which, opened, *stat = map(int, rows[start + mode - 6].split())
            assert (arg, which) == (index, mode), result
            if status is None:
                assert opened > 0 and stat == [-95], result
            else:
                assert opened == status and not stat, result
        assert rows[start+2:start+4] == [f"path {index} -95", f"unix {index} -95"], result
    for row, host in zip(rows[13:17], ("::1", "[::1]", "::", "127.0.0.1"), strict=True):
        label, addr, handle, port = row.split()
        assert (label, addr) == ("listen", host) and int(handle) > 0 and 0 < int(port) <= 65535, result
    assert rows[-1] == "nodelay 0 0 -22 -9", result


def execute(name, binary, env):
    if name == "host_additions":
        host_additions(binary, env)
        return
    if name == "echo":
        exercise(binary, env)
        return
    # Both values occupy four UTF-8 bytes. Exercise a quoted argument and a UTF-16 pair.
    arg, value = "A é", "🍣"
    start = time.time_ns() // 1_000_000
    result = subprocess.run([binary, arg], cwd=binary.parent, env={**env, "MAKOTO_TEST": value},
                            capture_output=True, timeout=30, input=b"", check=True)
    assert not result.stderr, result
    if name == "gate":
        assert result.stdout == b"nonzero\n", result
    else:
        data, millis, end = result.stdout.split(b"\n")
        assert data == (arg + value).encode() and not end, result
        assert start - 1000 <= int(millis) <= time.time_ns() // 1_000_000 + 1000, result


def qualify(tool, arch, tmp, name, count, observer=None):
    package = tmp / name
    env = {**os.environ, "PATH": str(tmp / "empty"), "ELAN_HOME": str(tmp / "absent"),
           "KAMOTSU_EVIDENCE_CACHE": "off", "KAMOTSU_JOBS": "2"}

    def run(*args, refusal=None, cases=None):
        result = subprocess.run([tool, "--message-format", "json", *args], env=env, cwd=package,
                                input=b"", capture_output=True, timeout=600)
        detail = (name, args, result.returncode, (result.stdout + result.stderr)[-2000:])
        assert result.returncode == (1 if refusal else 0), detail
        records = list(map(json.loads, result.stdout.splitlines()))
        if refusal:
            assert any(r.get("code") == refusal or refusal in r.get("notes", []) for r in records), detail
        if cases:
            for kind, count in cases.items():
                rows = [r for r in records if r["kind"] == kind]
                interpreted = [r["name"] for r in rows if r["mode"] == "interpreter"]
                native = [r["name"] for r in rows if r["mode"] == "native" and r["skipped"] is False]
                assert len(rows) == 2 * count and len(interpreted) == count and native == interpreted, detail
                assert all(r["passed"] is True for r in rows), detail
        return {r["kind"]: r for r in records}

    recipe, machine = TARGETS[arch]
    if name in ("files", "echo"):
        review = run("review", "--write", "payload.json")["review"]
        assert review["subject"]["interfaces"] and review["digest"] == digest(
            "review", (package / "payload.json").read_bytes())
        run("test", "--native", cases={"example": 2} if name == "files" else {"test": 4, "example": 14})
    run("build", "--release", refusal="O0915")
    assert not (package / "target/release").exists()
    baseline = None
    for mode in ("--native-proofs", "--locked"):
        built = run("build", "--release", "--unreviewed", mode)
        release = built["release"]
        stats = built["witness-cache"]
        assert stats["searches"] == stats["replays"] == count and stats["cache_hits"] == stats["rejected"] == 0
        assert release["obligations"] == count and release["reviewed"] is False
        pointer = (package / "target/release").read_bytes()
        generation = release["ofuda"].removeprefix("sha256:")
        assert pointer == f"{generation}\n".encode()
        directory = package / "target/releases" / generation
        assert directory.samefile(release["generation"])
        binary, cert = directory / f"{name}.exe", directory / f"{name}.ofuda"
        image, raw = binary.read_bytes(), cert.read_bytes()
        assert pe_machine(image) == machine
        receipt = json.loads(raw)
        codegen = receipt["codegen"]
        assert codegen["recipe"]["id"] == recipe and codegen["target"] == f"{arch}-pc-windows-msvc"
        assert codegen["reproducible"] is True and codegen["evidence_kind"] == "trusted-native-rebuild"
        assert receipt["stage"] == "S0" and receipt["partial"] == PARTIAL[name]
        assert receipt["toolchain"]["makoto"] == "0.2.0"
        assert receipt["toolchain"]["saniwa_profile"] == "makoto-linear/4"
        assert receipt["package_policy"]["verdict"] == "pass" and receipt["assumptions"] == []
        assert receipt["summary"] == dict(proved=count, total=count, assumed=0, open=0)
        assert len(receipt["obligations"]) == count
        assert all(goal["status"] == "proved" and not goal["axioms"] for goal in receipt["obligations"])
        runtime = receipt["runtime"]
        assert (runtime["workers"], runtime["max_handles"]) == RUNTIME[name] and runtime["task_stack_kib"] == 256
        component, = runtime["components"]
        assert component["id"] == "windows-host-runtime/1", component
        verify = ["verify", "--unreviewed", "--policy", "Kotowari.toml"]
        verdict = run(*verify, cert, binary)["verify"]
        assert verdict["outcome"] == "accepted" and verdict["reviewed"] is False
        assert verdict["artifact"] == release["artifact"] == digest("artifact", image)
        assert verdict["ofuda"] == release["ofuda"] == digest("ofuda", raw)
        if name == "echo" and observer and baseline is None:
            subprocess.run([sys.executable, "-B", ROOT / "formal/lean/audit/NativeProof/echo_delivery.py",
                            "--observer", observer, "--package", package, "--ofuda", cert], check=True)
        execute(name, binary, env)

        files = {p.relative_to(directory): p.read_bytes() for p in directory.rglob("*") if p.is_file()}
        snapshot = (pointer, files, (package / "Kamotsu.lock").read_bytes())
        if baseline is None:
            baseline = snapshot
            run("verify", "--policy", "Kotowari.toml", cert, binary, refusal="O0915")
            changed = package / "changed.exe"
            changed.write_bytes(image + b"!")
            run(*verify, cert, changed, refusal="K0403")
            copy = shutil.copytree(directory, package / "changed") / cert.name
            copy.write_bytes(raw.replace(component["digest"].encode(), digest("tool", b"changed").encode()))
            run(*verify, copy, binary, refusal="refused at verification step 4")
            copy.write_bytes(raw)
            witness = min((copy.parent / f"{name}.evidence").iterdir())
            witness.write_bytes(witness.read_bytes() + b"!")
            run(*verify, copy, binary, refusal="O0804")
            (package / "target").rename(package / "first-build")
        else:
            assert snapshot == baseline, f"{name} locked release differs"
    print(f"{recipe} {name} passed {count} proofs, verification, execution and locked reproduction", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kamotsu", type=Path, default=ROOT / "target/release/kamotsu.exe")
    parser.add_argument("--observer", type=Path, help="cargo-built echo_core example for the delivery audit")
    parser.add_argument("--architecture", choices=TARGETS, help="expected Windows compiler target")
    args = parser.parse_args()
    if not __debug__ or os.name != "nt":
        parser.error("requires Windows ARM64 or x86-64 with Python assertions enabled")
    # Python can run under emulation. Use the compiler PE, independent of the Python process.
    tool = args.kamotsu.resolve()
    machine = pe_machine(tool.read_bytes())
    arch = next((name for name, (_, code) in TARGETS.items() if code == machine), None)
    if arch is None or args.architecture and arch != args.architecture:
        parser.error(f"unexpected kamotsu PE machine {machine:#06x}")
    with tempfile.TemporaryDirectory(prefix="makoto services ") as work:
        prepare(Path(work))
        for name, goals in FIXTURES.items():
            qualify(tool, arch, Path(work), name, goals, args.observer)
        shutil.copytree(ROOT / "examples/0.2/host_additions", Path(work) / "host_additions",
                        ignore=shutil.ignore_patterns("target", "Kamotsu.lock"))
        qualify(tool, arch, Path(work), "host_additions", 18)
