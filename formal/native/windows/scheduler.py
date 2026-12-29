"""Run native Windows I/O probes or compare compiled services with their Lean models."""

import argparse
from contextlib import ExitStack
import ctypes
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

import receipt
import refine
from core_binding import encoded, run_checker

WINDOWS = Path(__file__).resolve().parents[3] / "crates/makoto-cgen/src/recipe/windows"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def expectations(mode, *inputs, **fields):
    return json.loads(run_checker("windows/io_expectations", [], [encoded(dict(mode=mode, **fields)), *inputs]))


def native_cases():
    rows = expectations("native", fixtures=list(refine.FIXTURES), read=refine.READ_ERROR.hex())
    for name, source, denied, (status, out, err) in rows:
        yield name, source, denied, (status, bytes.fromhex(out), bytes.fromhex(err))


def kernel32(arch):
    if os.name != "nt":
        raise ValueError("run the native I/O checks on Windows")
    api = ctypes.WinDLL("kernel32", use_last_error=True)
    process, native = ctypes.c_ushort(), ctypes.c_ushort()
    # The host architecture matters even when Python itself runs under emulation.
    if not api.IsWow64Process2(ctypes.c_void_p(-1), ctypes.byref(process), ctypes.byref(native)):
        raise ctypes.WinError(ctypes.get_last_error())
    if native.value != receipt.MACHINES[arch]:
        raise ValueError(f"{arch} is not the native Windows architecture")
    return api


def probe(operation, stream, error):
    """Check a one-byte Kernel32 request on the actual handle passed to the child."""
    import msvcrt

    handle = ctypes.c_void_p(msvcrt.get_osfhandle(stream.fileno()))
    byte, count = ctypes.c_ubyte(), ctypes.c_ulong()
    ok = operation(handle, ctypes.byref(byte), 1, ctypes.byref(count), None)
    code = 0 if ok else ctypes.get_last_error()
    if code != error or count.value != 0:
        raise ValueError(f"expected error {error} and zero bytes, got {code} and {count.value} bytes")


def observe(api, binary, source, denied):
    with tempfile.TemporaryDirectory(prefix="windows-io-") as tmp, ExitStack() as stack:
        path = Path(tmp)
        if source in ("closed", "byte-then-closed"):
            reader, writer = os.pipe()
            stdin = stack.enter_context(os.fdopen(reader, "rb", buffering=0))
            with os.fdopen(writer, "wb") as send:
                if source == "byte-then-closed":
                    send.write(b"\0")
            if source == "closed":
                probe(api.ReadFile, stdin, 109)
        else:
            empty = path / "input"
            empty.touch()
            stdin = stack.enter_context(empty.open("wb" if source == "write-only" else "rb"))
            probe(api.ReadFile, stdin, 5 if source == "write-only" else 0)

        handles = dict(stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        if denied:
            destination = path / denied
            destination.touch()
            handles[denied] = stack.enter_context(destination.open("rb"))
            probe(api.WriteFile, handles[denied], 5)
        result = subprocess.run([binary], cwd=path, stdin=stdin, **handles, timeout=30)
        if source == "byte-then-closed":
            probe(api.ReadFile, stdin, 109)
        stdout = destination.read_bytes() if denied == "stdout" else result.stdout
        stderr = destination.read_bytes() if denied == "stderr" else result.stderr
        return result.returncode, stdout, stderr


def check_native(arch, directory):
    api = kernel32(arch)
    builds = set()
    images = {}
    for name, count in refine.FIXTURES.items():
        binary = directory / f"{name}.exe"
        image = binary.read_bytes()
        receipt.parse_image(image, arch)
        raw = (directory / f"{name}.ofuda").read_bytes()
        verdict = json.loads((directory / f"{name}.json").read_bytes())
        _, build = receipt.bind(name, count, arch, image, raw, verdict)
        builds.add(build)
        images[name] = binary, image
    if len(builds) != 1:
        raise ValueError("mixed Windows producer builds")

    scenarios = list(native_cases())
    for name, source, denied, expected in scenarios:
        binary, image = images[name]
        if binary.read_bytes() != image:
            raise ValueError(f"{name}: changed executable")
        actual = observe(api, binary, source, denied)
        if actual != expected:
            raise ValueError(f"{name} stdin={source} denied={denied}: {actual!r}, expected {expected!r}")
    print(f"{arch}: {len(scenarios)} native Windows I/O cases matched across {len(images)} linked executables")


def check_histories(raw):
    try:
        accepted = expectations("check", raw)
    except ValueError as exc:
        raise ValueError("unexpected scheduler history") from exc
    require(accepted is True, "unexpected scheduler history")


def publication_child(args, *, cwd, timeout):
    return subprocess.run(args, cwd=cwd, timeout=timeout)


def check_publication(executable, directory):
    # Neither a graceful exit nor a delayed read in the original process
    # can stand in for fresh opens by the parent after child termination.
    for step in range(10):
        root = directory / f"cut-{step}"
        data = root / "d"
        data.mkdir(parents=True)
        result = publication_child([executable, str(step)], cwd=root, timeout=30)
        actual = {p.name: list(p.read_bytes()) for p in data.iterdir()}
        linked = "live" in actual and "tmp" in actual and (data / "live").samefile(data / "tmp")
        try:
            accepted = expectations("publication", step=step, status=result.returncode, files=actual, linked=linked)
        except ValueError as exc:
            raise ValueError(f"unexpected publication at cut {step} with status {result.returncode}: {actual}") from exc
        require(accepted is True, f"unexpected publication at cut {step}")


def check_walk(executable, directory):
    root = directory / "walk"
    real = root / "real"
    real.mkdir(parents=True)
    (real / "雪").write_bytes(b"makoto")
    # NTFS directory junctions need neither developer mode nor symlink privilege.
    subprocess.run(["cmd.exe", "/d", "/c", "mklink", "/J", "junction", "real"], cwd=root,
                   check=True, stdout=subprocess.DEVNULL, timeout=30)
    plan = expectations("walk", base=root.as_posix(), native=str(real / "雪"))
    cases = {path: (file_result, dir_result) for path, file_result, dir_result in plan}
    for path, expected in cases.items():
        status = subprocess.run([executable, path, "walk"], cwd=root, timeout=30).returncode
        actual = tuple(n - 125 for n in divmod(status - 100000, 256))
        if actual != expected:
            raise ValueError(f"unexpected file/directory walk for {path!r}: {actual}, expected {expected}")
    print(f"NTFS walk passed {len(cases)} paths in both modes")


def check(clang, arch):
    kernel32(arch)
    machine = {"x86_64": "x64", "aarch64": "arm64"}[arch]
    cc = [clang, "--no-default-config", f"--target={arch}-pc-windows-msvc", "-nostdinc",
          "-ffreestanding", "-fno-strict-aliasing", "-O3", "-Wall", "-Wextra", "-Werror",
          "-I", WINDOWS / "include", "-I", WINDOWS, "-I", WINDOWS.parents[1], "-c"]
    linker = clang.with_name("lld-link.exe")
    with tempfile.TemporaryDirectory() as temp:
        directory = Path(temp)

        def run(*args):
            subprocess.run(args, cwd=directory, check=True, timeout=30)

        run(*cc, "-DMAKOTO_SERVICES=1", WINDOWS / "runtime.c", "-o", "runtime.obj")
        run(*cc, WINDOWS / "stack.S", "-o", "stack.obj")
        run(*cc, Path(__file__).resolve().with_suffix(".c"), "-o", "scheduler.obj")
        probe = directory / "probe.def"
        probe.write_text("LIBRARY KERNEL32.dll\nEXPORTS\n    CreateNamedPipeW\n    ConnectNamedPipe\n    TerminateProcess\n",
                         encoding="ascii")
        libraries = []
        for name in ("kernel32", "services", "ntdll", "shell32", "advapi32", "ws2_32", "bcrypt", "probe"):
            source = probe if name == "probe" else WINDOWS / f"{name}.def"
            libraries.append(f"{name}.lib")
            run(linker, "/lib", f"/machine:{machine}", f"/def:{source}", f"/out:{libraries[-1]}")
        run(linker, f"/machine:{machine}", "/subsystem:console", "/entry:makoto_service_entry",
            "/nodefaultlib", "/WX", "/out:scheduler.exe", "runtime.obj", "stack.obj",
            "scheduler.obj", *libraries)
        check_histories(subprocess.check_output([directory / "scheduler.exe"], cwd=directory, timeout=30))
        check_walk(directory / "scheduler.exe", directory)
        check_publication(directory / "scheduler.exe", directory)
    print(f"{arch} Windows scheduler matched eight transfer and four DNS histories, passed directory flush controls")
    print("NTFS publication passed eight abrupt termination points and two flush failures")


CLOCKS = {"steady": "mk_os_steady_ms", "ms": "mk_os_unix_ms", "seconds": "mk_os_unix_seconds"}


def clock_sections(arch):
    """Read the length and packed bytes from the six cases of the Lean definition."""
    source = Path(__file__).with_name("ClockMachine.lean").read_text(encoding="utf-8")
    rows = re.findall(r"^  \| (true|false), \.(\w+) => \((\d+), (0x[0-9a-f]+)\)$", source, re.M)
    expected = {(arm, name) for arm in ("true", "false") for name in CLOCKS}
    require(len(rows) == len(expected) and {(arm, name) for arm, name, _, _ in rows} == expected,
            "missing or unexpected clock section")
    selected = {name: int(value, 16).to_bytes(int(length), "little")
                for arm, name, length, value in rows if (arm == "true") == (arch == "aarch64")}
    return {symbol: selected[name] for name, symbol in CLOCKS.items()}


def yield_section(arch):
    source = Path(__file__).with_name("SchedulerMachine.lean").read_text(encoding="utf-8")
    arm = str(arch == "aarch64").lower()
    rows = re.findall(rf"^  \| {arm} => \((\d+), (0x[0-9a-f]+)\)$", source, re.M)
    require(len(rows) == 1, "missing or ambiguous Lean code section")
    length, value = rows[0]
    return int(value, 16).to_bytes(int(length), "little")


def compile_object(clang, arch):
    recipe = WINDOWS.with_suffix(".rs").read_text(encoding="utf-8")

    def flags(name):
        match = re.search(rf"const {name}: &\[&str\] = &\[([^\]]+)\];", recipe)
        require(match and re.fullmatch(r'(?:\s*"[^"]+",)+\s*', match[1]), f"expected literal {name}")
        return re.findall(r'"([^"]+)"', match[1])

    march = "armv8-a" if arch == "aarch64" else "x86-64"
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        shutil.copytree(WINDOWS / "include", root / "include")
        shutil.copyfile(WINDOWS.parents[1] / "rt_abi.h", root / "include/rt_abi.h")
        for header in ("fs.h", "net.h", "scheduler.h"):
            shutil.copyfile(WINDOWS / header, root / "include" / header)
        shutil.copyfile(WINDOWS / "services.c", root / "services.c")
        subprocess.run([clang, *flags("COMMON_CLANG"), "-target", f"{arch}-pc-windows-msvc",
                        f"-march={march}", *flags("C_FLAGS"), "-MD", "-MF", "services.d", "-MT",
                        "program.o", "-c", "services.c", "-o", "services.obj"], cwd=root, check=True, timeout=60)
        return (root / "services.obj").read_bytes()


def check_object(mode, arch, data):
    # These bytes come from the Lean model, independently of the checked object.
    sections = list(clock_sections(arch).values()) if mode == "clocks" else [yield_section(arch)]
    result = run_checker("windows/coff_checks", [], [mode.encode(), arch.encode(), data, *sections])
    return int(result)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("probe", "clocks", "machine", "native-io"), nargs="?", default="probe",
                        help="run the scheduler probe (default), check a COFF object, or probe local executables")
    parser.add_argument("--inputs", type=Path, help="trusted local export from check-windows-release.py")
    parser.add_argument("--architecture", choices=receipt.MACHINES, required=True)
    parser.add_argument("--clang", type=Path, default=Path("C:/Program Files/LLVM/bin/clang.exe"))
    options = parser.parse_args()
    if (options.mode == "native-io") != bool(options.inputs):
        parser.error("--inputs is required only for native-io")
    try:
        arch = options.architecture
        clang = options.clang.resolve()
        if options.mode == "native-io":
            check_native(arch, options.inputs.resolve())
        elif options.mode == "probe":
            check(clang, arch)
        else:
            count = check_object(options.mode, arch, compile_object(clang, arch))
            if options.mode == "clocks":
                require(count == len(CLOCKS), "missing clock functions")
                print(f"{arch} matched all three service clock functions and both Windows imports")
            else:
                print(f"{arch} matched mk_rt_yield, worker storage and all relocations, rejected {count} edits")
    except (ValueError, OSError, subprocess.SubprocessError) as error:
        labels = {"probe": "scheduler", "machine": "scheduler COFF", "clocks": "clock", "native-io": "native I/O"}
        label = labels[options.mode]
        parser.exit(1, f"{label} check failed: {error}\n")
