"""Build Windows static OpenSSL and blst into target/windows-crypto/<architecture>.

A VS 2022 or 2026 C++ installation and Windows SDK supply the compiler, CRT and SDK
imports. The two portable build tools and the provider sources are pinned
in the compiler's providers.json. No installation or shell activation is needed.
"""

import argparse
from contextlib import contextmanager
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
WORK = ROOT / "target/windows-crypto"
LOCK = ROOT / "crates/makoto-cgen/src/recipe/windows/providers.json"
TARGETS = {
    "x86_64": ("x64", 0x8664, "VC-WIN64A", "x86_64"),
    "aarch64": ("arm64", 0xAA64, "VC-WIN64-ARM", "armv8"),
}
IMPORTS = ("kernel32", "advapi32", "user32", "crypt32", "bcrypt", "shell32")
# no-apps and no-shared need no DLLs or provider modules at run time.
# The build prefix is inert and independent of the staging directory.
OPENSSL_OPTIONS = [
    "no-asm", "no-shared", "no-module", "no-dso", "no-legacy", "no-engine",
    "no-autoload-config", "no-apps", "no-tests", "no-docs", "no-makedepend",
    "--prefix=C:/Makoto/windows-crypto", "--openssldir=C:/Makoto/windows-crypto/ssl",
]


def version(path):
    return tuple(map(int, path.name.split(".")))


def tool_versions(directory, pattern, preferred):
    # Prefer the qualified CRT and SDK even when VS installs several side by
    # side. Other installations still have to pass the same PE inspection.
    def rank(path):
        parts = version(path)
        return parts[:len(preferred)] == preferred, parts

    return sorted(directory.glob(pattern), key=rank, reverse=True)


def msvc_environment(arch, cross_tools=None):
    """Return an isolated child environment for the providers or a bridge object."""
    target = TARGETS[arch][0]
    program_files = Path(os.environ["ProgramFiles(x86)"])
    vswhere = program_files / "Microsoft Visual Studio/Installer/vswhere.exe"
    roots = subprocess.check_output(
        [vswhere, "-products", "*", "-version", "[17.0,19.0)", "-property", "installationPath", "-utf8"],
        encoding="utf-8-sig").splitlines()
    system = Path(os.environ["SystemRoot"])
    sdk = program_files / "Windows Kits/10"
    # Python may itself be emulated on an ARM64 runner. Prefer native tools
    # and also check the other VS host directory for the requested target.
    hosts = ("arm64", "x64") if platform.machine().lower() in ("arm64", "aarch64") else ("x64", "arm64")
    for root in roots:
        for vc in tool_versions(Path(root) / "VC/Tools/MSVC", "14.*", (14, 44)):
            tools = Path(cross_tools).resolve() if cross_tools else vc
            if tools.name != vc.name or not (tools / "lib" / target / "libcmt.lib").is_file():
                continue
            for host in hosts:
                binaries = tools / "bin" / ("Host" + host) / target
                assembler = "armasm64.exe" if target == "arm64" else "ml64.exe"
                if not all((binaries / tool).is_file() for tool in ("cl.exe", "lib.exe", assembler)):
                    continue
                for kit in tool_versions(sdk / "Lib", "10.*", (10, 0, 26100, 0)):
                    include = sdk / "Include" / kit.name
                    ucrt, um = kit / "ucrt" / target, kit / "um" / target
                    if not (ucrt / "libucrt.lib").is_file() or not (um / "kernel32.lib").is_file():
                        continue
                    includes = [vc / "include", *(include / part for part in ("ucrt", "shared", "um", "winrt"))]
                    path = [binaries, sdk / "bin" / kit.name / host, system / "System32", system]
                    # Exclude ambient CL, LINK, Perl, make and OpenSSL overrides.
                    env = {k: os.environ[k] for k in ("SystemRoot", "WINDIR", "COMSPEC", "TEMP", "TMP",
                                                      "ProgramFiles", "ProgramFiles(x86)", "ProgramData",
                                                      "SystemDrive", "PATHEXT") if k in os.environ}
                    env.update(PATH=os.pathsep.join(map(str, path)),
                               INCLUDE=os.pathsep.join(map(str, includes)),
                               LIB=os.pathsep.join(map(str, (tools / "lib" / target, ucrt, um))),
                               LC_ALL="C", LANG="C", VSLANG="1033", SOURCE_DATE_EPOCH="1700000000",
                               VSCMD_ARG_TGT_ARCH=target, VSCMD_ARG_HOST_ARCH=host)
                    return env
    raise RuntimeError(f"need VS 2022 or 2026 C++ tools, CRT and a Windows SDK for {target}")


def sha256(path):
    with path.open("rb") as data:
        return hashlib.file_digest(data, "sha256").hexdigest()


def source(pin, cache, offline=False):
    """Check the publisher's SHA-256 on every build, including cache hits."""
    archive = cache / pin["url"].rsplit("/", 1)[-1]
    if not archive.exists() and not offline:
        with tempfile.TemporaryDirectory(dir=cache) as download:
            partial = Path(download) / archive.name
            curl = Path(os.environ["SystemRoot"]) / "System32/curl.exe"
            subprocess.run([curl, "--disable", "--proto", "=https", "--proto-redir", "=https",
                            "-fsSL", "--retry", "3", "-o", partial, pin["url"]], check=True)
            if sha256(partial) != pin["sha256"]:
                raise ValueError(f"wrong SHA-256 for download {archive.name}")
            partial.replace(archive)
    if not archive.is_file() or sha256(archive) != pin["sha256"]:
        raise ValueError(f"missing or wrong SHA-256 for {archive}")
    return archive


def extract(work, offline):
    lock = json.loads(LOCK.read_bytes())
    if lock["schema"] != "makoto.windows-providers.v1":
        raise ValueError("unknown Windows provider lock")
    cache = WORK / "sources"
    cache.mkdir(exist_ok=True)
    tar = Path(os.environ["SystemRoot"]) / "System32/tar.exe"
    for name, members in [("openssl", []), ("blst", []), ("perl", ["perl/bin", "perl/lib"]),
                          ("jom", ["jom.exe"])]:
        archive = source(lock[name], cache, offline)
        subprocess.run([tar, "-xf", archive, "-C", work, *members], check=True)
    return (work / ("openssl-" + lock["openssl"]["version"]),
            work / ("blst-" + lock["blst"]["version"]) / "blst")


# The librarian stamps each member header, and the assemblers also stamp
# the embedded COFF object. Keep every offset, symbol and code byte intact.
def reproducible_archive(source, machine):
    data = bytearray(source.read_bytes())
    if not data.startswith(b"!<arch>\n"):
        raise ValueError(f"not a COFF library: {source}")
    pos, count = 8, 0
    while pos < len(data):
        header = data[pos:pos + 60]
        if len(header) != 60 or header[58:] != b"`\n":
            raise ValueError(f"bad archive header in {source}")
        size = int(header[48:58])
        body = pos + 60
        if size < 0 or body + size > len(data):
            raise ValueError(f"bad archive member size in {source}")
        data[pos + 16:pos + 28] = b"0           "
        if header[:16].rstrip() not in (b"/", b"//"):
            if size < 20 or int.from_bytes(data[body:body + 2], "little") != machine:
                raise ValueError(f"wrong COFF machine in {source}")
            data[body + 4:body + 8] = bytes(4)
            count += 1
        pos = body + size + size % 2
    if not count or pos != len(data):
        raise ValueError(f"empty or truncated archive: {source}")
    return bytes(data)


def openssl(directory, arch, env, jobs):
    print(f"Building {directory.name} for {arch}", flush=True)
    jom = directory.parent / "jom.exe"
    perl = directory.parent / "perl/bin"
    env = dict(env, PATH=str(perl) + os.pathsep + env["PATH"])
    subprocess.run([perl / "perl.exe", "Configure", TARGETS[arch][2], *OPENSSL_OPTIONS],
                   cwd=directory, env=env, check=True)
    # Replace the shared /Zi PDB with a release compile without debug data.
    # Finish all generated headers before parallel compilation starts.
    flags = "LIB_CFLAGS=/MT /Zl /GF /Gy /W3 /wd4090 /nologo /O2 /Brepro"
    for goals in [["build_generated"], [flags, "libcrypto.lib", "libssl.lib"]]:
        cmd = [jom, "-j", str(jobs), *goals]
        run = subprocess.run(cmd, cwd=directory, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if run.returncode:
            raise RuntimeError(f"OpenSSL failed\n{run.stdout[-6000:].decode(errors='replace')}")


def blst(directory, arch, env):
    print(f"Building blst for {arch}", flush=True)
    tools = Path(env["PATH"].split(os.pathsep)[0])

    def run(tool, *args):
        subprocess.run([tools / tool, *args], cwd=directory, env=env, check=True)

    # Follow the upstream crate's portable MSVC build, including its Win64
    # assembly for the target rather than choosing extensions on this CPU.
    run("cl.exe", "/nologo", "/O2", "/MT", "/Zl", "/Brepro", "/D__BLST_PORTABLE__",
        "/c", "src/server.c", "/Foserver.obj")
    objects = ["server.obj"]
    for asm in sorted((directory / "build/win64").glob("*-" + TARGETS[arch][3] + ".asm")):
        obj = asm.stem + ".obj"
        if arch == "x86_64":
            run("ml64.exe", "/nologo", "/c", "/Fo" + obj, asm.relative_to(directory))
        else:
            run("armasm64.exe", "-nologo", "-o", obj, asm.relative_to(directory))
        objects.append(obj)
    if len(objects) == 1:
        raise ValueError(f"missing blst assembly for {arch}")
    run("lib.exe", "/nologo", "/Brepro", "/out:blst.lib", *objects)


def stage(prefix, ssl, bls, arch, env):
    machine = TARGETS[arch][1]
    lib, include = prefix / "lib", prefix / "include"
    lib.mkdir(parents=True)
    (include / "openssl").mkdir(parents=True)
    for header in (ssl / "include/openssl").glob("*.h"):
        shutil.copyfile(header, include / "openssl" / header.name)
    for name in ("blst.h", "blst_aux.h"):
        shutil.copyfile(bls / "bindings" / name, include / name)
    for src in (ssl / "libssl.lib", ssl / "libcrypto.lib", bls / "blst.lib"):
        (lib / src.name).write_bytes(reproducible_archive(src, machine))
    crt, ucrt, sdk = map(Path, env["LIB"].split(os.pathsep))
    for where, names in [(crt, ("libcmt", "libvcruntime")), (ucrt, ("libucrt",)), (sdk, IMPORTS)]:
        for name in names:
            shutil.copyfile(where / (name + ".lib"), lib / (name + ".lib"))


@contextmanager
def build_directory(arch):
    # MSVC records the absolute object name in CodeView even with /Brepro.
    # Keep it stable across rebuilds with the same tools and checkout path.
    # Never reuse or clean a pre-existing tree, including a concurrent build.
    directory = WORK / ("build-" + arch)
    directory.mkdir()
    try:
        yield directory
    finally:
        if directory.resolve() != WORK.resolve() / directory.name or directory.is_symlink():
            raise ValueError(f"unexpected provider build path: {directory}")
        shutil.rmtree(directory)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--architecture", required=True, choices=TARGETS)
    parser.add_argument("--jobs", type=int, default=min(os.cpu_count() or 1, 6))
    parser.add_argument("--offline", action="store_true", help="require all four pinned downloads in the cache")
    parser.add_argument("--cross-tools", type=Path, help="matching VC/Tools/MSVC/<version> cross tools and CRT")
    parser.add_argument("--check", action="store_true", help="rebuild and compare every supplied file without installing")
    args = parser.parse_args()
    if os.name != "nt" or args.jobs < 1:
        parser.error("requires Windows and a positive job count")
    arch = args.architecture
    env = msvc_environment(arch, args.cross_tools)
    print("Compiler tools:", env["PATH"].split(os.pathsep)[0], flush=True)
    print("CRT and SDK:", env["LIB"], flush=True)
    WORK.mkdir(parents=True, exist_ok=True)
    with build_directory(arch) as work:
        ssl, bls = extract(work, args.offline)
        blst(bls, arch, env)
        openssl(ssl, arch, env, args.jobs)
        stage(work / "prefix", ssl, bls, arch, env)
        for file in sorted((work / "prefix").rglob("*")):
            if not file.is_file():
                continue
            dest = WORK / arch / file.relative_to(work / "prefix")
            if args.check:
                if not dest.is_file() or sha256(file) != sha256(dest):
                    raise ValueError(f"provider rebuild differs at {dest}")
            else:
                dest.parent.mkdir(parents=True, exist_ok=True)
                file.replace(dest)
    print("Verified" if args.check else "Installed", WORK / arch)


if __name__ == "__main__":
    main()
