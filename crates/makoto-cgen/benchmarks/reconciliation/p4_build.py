#!/usr/bin/env python3
"""Build or verify both Linux x86-64 P4 programs without executing either.

Both use the object from the selected Linux guest and the same paired trial
driver. Only the Rust columns implementation in selfcheck.rs differs. The
default selects grouped. Use --count to select count-first explicitly.

Run check_bundle on the Linux host from trusted copies of this module and
linux_elf.py. The full check also reconstructs the inputs from the archive.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import struct
import subprocess

import linux_elf


HERE = Path(__file__).resolve().parent
MANIFEST = "5c181c2a3aea167dddf0b19ae0738f3a407d2c66cc98bf483a239377aefa511d"
COUNT_MANIFEST = "8afeeb2e2a732b6e71ee21cefdb9cac7481e7f33c5731ad0116154331fdc4874"
TARGET = "x86_64-unknown-linux-musl"
CASES = ("original", "difference")
RUST = ("main.rs", "selfcheck.rs", "oracles.rs", "timing.rs")
COMMAND = [
    "rustc", "--edition=2021", "--target", TARGET,
    "-C", "linker=rust-lld", "-C", "link-self-contained=yes",
    "--cfg", "inline_port", "--cfg", "thread_cpu",
    "-C", "opt-level=3", "-C", "codegen-units=1", "-C", "lto=fat",
    "-C", "link-arg=../kernel.o", "main.rs", "-o", "measure",
]


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def digest(data):
    return sha256(data).hexdigest()


def pin(*, count=False):
    return COUNT_MANIFEST if count else MANIFEST


def inputs(archive, *, count=False):
    """Regenerate the stronger control, using only trusted checkout code."""
    import grouped_runs
    import mixes
    import room_linux

    run = archive / ("count-run" if count else "grouped-run")
    release = room_linux.release(archive, grouped=not count, count=count)
    builds = room_linux.COUNT_BUILDS if count else room_linux.GROUPED_BUILDS
    linux, transcript = room_linux.artifacts(archive / "linux", "amd64", release["sources"],
                                             builds=builds)
    if count:
        room_linux.results(archive / "linux/amd64/console.log", "x86_64", transcript)
    manifest = (run / "manifest.json").read_bytes()
    require(digest(manifest) == release["manifest"], "changed release manifest")
    meta = json.loads(manifest)
    files = {"kernel.c": (run / "kernel.c").read_bytes(),
             "kernel.o": (archive / "linux/amd64/kernel.o").read_bytes()}
    for name, data in files.items():
        require(digest(data) == linux["inputs"][name], "changed Linux input " + name)

    original = {name: (run / name).read_bytes() for name in RUST}
    for name, data in original.items():
        require(digest(data) == meta["files"][name], "changed Rust input " + name)
    require(original["main.rs"] == (HERE / "main.rs").read_bytes(), "changed trial driver")
    matched = mixes.matching_reference(run, grouped_runs.REFERENCES["difference"])
    for case in CASES:
        files.update({case + "/" + name: data for name, data in original.items()})
    files["difference/selfcheck.rs"] = matched
    info = dict(format=1, target=TARGET, command=COMMAND, thread_cpu=True,
                release=release["manifest"], linux_build=linux["build_sha256"],
                rustc=meta["versions"]["rustc"], exports=linux["exports"])
    return info, files


def static_pie(data):
    """Check the x86-64 PIE marker and absence of a loader or needed libraries."""
    require(len(data) >= 64 and data[:6] == b"\x7fELF\x02\x01"
            and struct.unpack_from("<HH", data, 16) == (3, 62), "expected x86-64 ELF PIE")
    offset, = struct.unpack_from("<Q", data, 32)
    size, count = struct.unpack_from("<HH", data, 54)
    require(size == 56 and offset + size * count <= len(data), "invalid ELF program headers")
    headers = [struct.unpack_from("<IIQQQQQQ", data, offset + i * size) for i in range(count)]
    require(not any(row[0] == 3 for row in headers), "unexpected ELF interpreter")
    dynamic = [(row[2], row[5]) for row in headers if row[0] == 2]
    require(len(dynamic) == 1, "expected one PT_DYNAMIC")
    start, length = dynamic[0]
    require(length and length % 16 == 0 and start + length <= len(data), "invalid dynamic table")
    entries = list(struct.iter_unpack("<QQ", data[start:start + length]))
    require(not any(tag == 1 for tag, _ in entries), "unexpected DT_NEEDED")
    require(any(tag == 0x6ffffffb and value & 0x08000000 for tag, value in entries),
            "missing DF_1_PIE")


def inventory(out, expected=None):
    """Read all payload digests and compare the linked code with the object."""
    names = {"kernel.c", "kernel.o"}
    for case in CASES:
        names.update(case + "/" + name for name in (*RUST, "measure"))
    files = {}
    for path in out.rglob("*"):
        name = path.relative_to(out).as_posix()
        require(not path.is_symlink(), "unexpected symlink " + name)
        if name in CASES and path.is_dir():
            continue
        require(path.is_file(), "unexpected entry " + name)
        if name == "manifest.json":
            continue
        require(name in names, "unexpected file " + name)
        files[name] = digest(path.read_bytes())
    require(files.keys() == names, "incomplete P4 bundle")
    if expected is not None:
        require(files == expected, "different P4 bundle")
    functions = linux_elf.functions(out / "kernel.o", relocatable=True)
    for case in CASES:
        static_pie((out / case / "measure").read_bytes())
        linked = linux_elf.functions(out / case / "measure")
        require(linked == functions, "changed linked functions in " + case)
    exports = {name: {"bytes": len(data), "sha256": digest(data)}
               for name, data in functions.items()}
    return files, exports


def check_bundle(out, *, count=False):
    """Verify the entire bundle against a trusted manifest pin, offline."""
    path = out / "manifest.json"
    require(path.is_file() and not path.is_symlink(), "missing P4 manifest")
    data = path.read_bytes()
    require(digest(data) == pin(count=count), "unexpected P4 manifest")
    info = json.loads(data)
    _, exports = inventory(out, info["files"])
    require(exports == info["exports"], "different P4 exports")
    return info


def check(archive, out, *, count=False):
    info = check_bundle(out, count=count)
    expected, files = inputs(archive, count=count)
    require(all(info[key] == value for key, value in expected.items()), "different build metadata")
    for name, data in files.items():
        require(digest(data) == info["files"][name], "different staged input " + name)
    return info


def build(archive, out, *, count=False):
    info, files = inputs(archive, count=count)
    version = subprocess.check_output(["rustc", "--version"], text=True).strip()
    require(version == info["rustc"], "different rustc version")
    out.mkdir()
    for case in CASES:
        (out / case).mkdir()
    for name, data in files.items():
        (out / name).write_bytes(data)
    for case in CASES:
        subprocess.run(COMMAND, cwd=out / case, check=True)
    info["files"], exports = inventory(out)
    require(exports == info["exports"], "different Linux functions")
    raw = (json.dumps(info, sort_keys=True, indent=2) + "\n").encode()
    require(digest(raw) == pin(count=count), "P4 rebuild differs from the pinned pair")
    (out / "manifest.json").write_bytes(raw)
    return check_bundle(out, count=count)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", required=True, type=Path, help="selected release directory")
    parser.add_argument("--count", action="store_true", help="select count-first (default grouped)")
    parser.add_argument("--out", type=Path, help="bundle directory (default ARCHIVE/p4)")
    parser.add_argument("--check", action="store_true", help="verify only, without building")
    args = parser.parse_args()
    run = check if args.check else build
    report = run(args.archive, args.out or args.archive / "p4", count=args.count)
    print(json.dumps(report, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
