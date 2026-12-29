"""Build the static OpenSSL provider of macOS or Linux from the pinned source.

The source archive must already be on this host: name it with --archive or
MAKOTO_OPENSSL_ARCHIVE. This script never downloads. It builds twice, in two
directories, and installs only when every file of both builds is equal. The
result is target/unix-crypto/<target>, for MAKOTO_UNIX_CRYPTO.

A correct provider.lock binds bytes. It does not show who built them or from
what. The compiler links a provider into a release only when its own list,
unix-providers-qualified.txt, names the lock. Enter the printed line there only
after a second person has repeated the build and got the same line.
"""

import argparse
import hashlib
import io
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import tarfile
import tempfile

ROOT = Path(__file__).resolve().parents[2]
RECIPE = ROOT / "crates/makoto-cgen/src/recipe"
HOSTS = {
    ("Darwin", "arm64"): "arm64-apple-macos",
    ("Linux", "aarch64"): "aarch64-unknown-linux-musl",
    ("Linux", "x86_64"): "x86_64-unknown-linux-musl",
}
ARCHIVES = ("libcrypto.a", "libssl.a")
XCODE = Path("/Applications/Xcode.app/Contents/Developer")


def tool(data):
    """The compiler's digest of a file or lock."""
    return "sha256:" + hashlib.sha256(b"makoto.tool.v1\0" + data).hexdigest()


def pin():
    record = json.loads((RECIPE / "windows/providers.json").read_bytes())
    if record["schema"] != "makoto.windows-providers.v1":
        raise ValueError("unknown provider pins")
    return {name: record["openssl"][name] for name in ("version", "sha256")}


def options(target):
    chosen = []
    for line in (RECIPE / "unix-provider-options.txt").read_text("ascii").splitlines():
        line = line.strip()
        if line and not line.startswith("#"):
            scope, option = line.split(" ", 1)
            if scope in ("*", target):
                chosen.append(option)
    return chosen


def inventory(target, prefix):
    """The lock the compiler requires for the files below `prefix`."""
    files = {}
    for path in [*(prefix / "include/openssl").iterdir(), *(prefix / "lib" / name for name in ARCHIVES)]:
        files[path.relative_to(prefix).as_posix()] = tool(path.read_bytes())
    record = {"schema": "makoto.unix-provider.v1", "target": target, "sources": {"openssl": pin()},
              "options": options(target), "files": files}
    return json.dumps(record, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("ascii")


def source(path):
    """The pinned archive, checked and extracted from one read of the file."""
    data = path.read_bytes()
    found = hashlib.sha256(data).hexdigest()
    if found != pin()["sha256"]:
        raise ValueError(f"{path} has SHA-256 {found}, the pinned OpenSSL source has {pin()['sha256']}")
    return data


def reproducible_archive(data, target):
    """Remove owner, date and mode from member headers. Offsets and contents stay."""
    data = bytearray(data)
    if data[:8] != b"!<arch>\n":
        raise ValueError("not a static archive")
    machine = {"aarch64-unknown-linux-musl": 183, "x86_64-unknown-linux-musl": 62}.get(target)
    position, count = 8, 0
    while position < len(data):
        header = bytes(data[position:position + 60])
        if len(header) != 60 or header[58:] != b"`\n":
            raise ValueError("bad archive member header")
        size, body = int(header[48:58]), position + 60
        if size < 0 or body + size > len(data):
            raise ValueError("bad archive member size")
        name = header[:16].rstrip()
        if name.startswith(b"#1/"):
            length = int(name[3:])
            name, start = bytes(data[body:body + length]).rstrip(b"\0"), body + length
        else:
            start = body
        if name != b"//":
            data[position + 16:position + 48] = b"0           0     0     100644  "
        if name not in (b"/", b"//", b"/SYM64/") and not name.startswith(b"__.SYMDEF"):
            member = bytes(data[start:body + size])
            if machine is None:
                valid = member[:8] == b"\xcf\xfa\xed\xfe\x0c\x00\x00\x01"
            else:
                valid = member[:6] == b"\x7fELF\x02\x01" and int.from_bytes(member[18:20], "little") == machine
            if not valid:
                raise ValueError(f"{name.decode(errors='replace')} is not an object for {target}")
            count += 1
        position = body + size + size % 2
    if not count or position != len(data):
        raise ValueError("empty or truncated archive")
    return bytes(data)


def environment(target):
    """The tools and an environment without any setting of the caller."""
    env = {"PATH": "/usr/bin:/bin:/usr/sbin:/sbin"}
    env.update(option[4:].split("=", 1) for option in options(target) if option.startswith("env "))
    if target == "arm64-apple-macos":
        binaries = XCODE / "Toolchains/XcodeDefault.xctoolchain/usr/bin"
        env.update(DEVELOPER_DIR=str(XCODE), SDKROOT=str(XCODE / "Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk"))
        tools = {"CC": binaries / "clang", "AR": binaries / "ar", "RANLIB": binaries / "ranlib"}
        make, places = XCODE / "usr/bin/make", {}
    else:
        # The compiler, its headers and the musl headers of the recipe (recipe/linux.rs).
        tools = {"CC": Path("/usr/bin/clang"), "AR": Path("/usr/bin/ar"), "RANLIB": Path("/usr/bin/ranlib")}
        llvm = tools["CC"].resolve().parents[1]
        resources = [p for p in (llvm / "lib/clang").glob("*") if (p / "include/stddef.h").is_file()]
        if len(resources) != 1:
            raise RuntimeError(f"need one Clang resource directory below {llvm}")
        make = Path("/usr/bin/make")
        places = {"{clang}": resources[0] / "include", "{musl}": Path("/usr/include") / f"{platform.machine()}-linux-musl"}
    for path in [*tools.values(), make, Path("/usr/bin/perl"), *places.values()]:
        if not path.exists():
            raise RuntimeError(f"missing build input {path}")
    return env, tools, make, places


def configuration(target, places):
    """The arguments of Configure, from the list the lock records."""
    name, arguments = None, []
    for option in options(target):
        if option.startswith("env "):
            continue
        if option.startswith("configure "):
            name = option.split(" ", 1)[1]
            continue
        for place, path in places.items():
            option = option.replace(place, str(path))
        if "{" in option:
            raise ValueError(f"unresolved option {option}")
        arguments.append(option)
    return [name, *arguments]


def build(target, archive, work, jobs):
    """One build of the checked source `archive` in the new directory `work`."""
    env, tools, make, places = environment(target)
    with tarfile.open(fileobj=io.BytesIO(archive), mode="r:gz") as files:
        files.extractall(work, filter="data")
    tree = work / f"openssl-{pin()['version']}"

    def run(*command):
        done = subprocess.run(list(map(str, command)), cwd=tree, env=env, stdin=subprocess.DEVNULL,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if done.returncode:
            raise RuntimeError(f"{command[0]} failed\n{done.stdout[-6000:].decode(errors='replace')}")

    run("/usr/bin/perl", "Configure", *configuration(target, places), *(f"{k}={v}" for k, v in tools.items()))
    run(make, "-j", jobs, "build_generated")
    run(make, "-j", jobs, *ARCHIVES)
    prefix = work / "prefix"
    (prefix / "include/openssl").mkdir(parents=True)
    (prefix / "lib").mkdir()
    for header in (tree / "include/openssl").glob("*.h"):
        shutil.copyfile(header, prefix / "include/openssl" / header.name)
    for name in ARCHIVES:
        data = reproducible_archive((tree / name).read_bytes(), target)
        if str(work).encode() in data:
            raise ValueError(f"{name} contains its build directory")
        (prefix / "lib" / name).write_bytes(data)
    (prefix / "provider.lock").write_bytes(inventory(target, prefix))
    return prefix


def contents(prefix):
    return {p.relative_to(prefix).as_posix(): p.read_bytes() for p in prefix.rglob("*") if p.is_file()}


def compare(one, two):
    one, two = contents(one), contents(two)
    differing = sorted(name for name in one.keys() | two.keys() if one.get(name) != two.get(name))
    if differing:
        raise ValueError(f"two builds differ in {', '.join(differing)}")


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--archive", type=Path, default=os.environ.get("MAKOTO_OPENSSL_ARCHIVE"),
                        help="the pinned OpenSSL source archive on this host")
    parser.add_argument("--output", type=Path, help="default: target/unix-crypto/<target>")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--check", action="store_true", help="build once and compare with the installed provider")
    args = parser.parse_args()
    target = HOSTS.get((platform.system(), platform.machine()))
    if not target:
        parser.error("requires macOS on Apple ARM64, or Linux on ARM64 or x86-64")
    if not args.archive:
        parser.error("name the source archive with --archive or MAKOTO_OPENSSL_ARCHIVE; nothing is downloaded")
    if args.jobs < 1:
        parser.error("requires a positive job count")
    output = args.output or ROOT / "target/unix-crypto" / target
    if output.exists() != args.check:
        parser.error(f"{output} {'does not exist' if args.check else 'exists; use --check or remove it'}")
    archive = source(args.archive)
    output.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="first-", dir=output.parent) as one:
        first = build(target, archive, Path(one).resolve(), args.jobs)
        if args.check:
            compare(first, output)
        else:
            with tempfile.TemporaryDirectory(prefix="second-", dir=output.parent) as two:
                compare(first, build(target, archive, Path(two).resolve(), args.jobs))
            first.replace(output)
    print("Verified" if args.check else "Installed", output)
    print(f"{target} {tool((output / 'provider.lock').read_bytes())}")


if __name__ == "__main__":
    main()
