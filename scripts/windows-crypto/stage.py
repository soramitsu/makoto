"""Compile static Windows bridge objects and seal the exact linker inputs."""
import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess

from build import msvc_environment

ROOT = Path(__file__).resolve().parents[2]
SRC = ROOT / "crates/makoto-cgen/src"
WINDOWS = SRC / "recipe/windows"


def tool(data):
    return "sha256:" + hashlib.sha256(b"makoto.tool.v1\0" + data).hexdigest()


def inventory(arch, prefix):
    lines = ["makoto.windows-provider.v1", f"{arch}-pc-windows-msvc"]
    for source in ("providers.json", "bridge.c", "crypto.c", "host_crypto.c", "rt_abi.h", "tls.c", "tls.h"):
        folder = SRC if source in ("host_crypto.c", "rt_abi.h") else WINDOWS
        lines.append(f"{source} {tool((folder / source).read_bytes())}")
    for name in sorted((WINDOWS / "provider-files.txt").read_text("ascii").splitlines()):
        data = (prefix / "lib" / name).read_bytes()
        if name.endswith(".obj") and data[:2] != {"x86_64": b"\x64\x86", "aarch64": b"\x64\xaa"}[arch]:
            raise ValueError(f"wrong COFF machine for {name}")
        if name.endswith(".lib") and not data.startswith(b"!<arch>\n"):
            raise ValueError(f"invalid static archive {name}")
        lines.append(f"lib/{name} {tool(data)}")
    return ("\n".join(lines) + "\n").encode("ascii")


def stage(arch, prefix, cross_tools=None, check=False):
    env = msvc_environment(arch, cross_tools)
    compiler = shutil.which("cl.exe", path=env["PATH"])
    if not compiler:
        raise RuntimeError("missing MSVC C compiler")
    for key in ("CL", "_CL_", "LINK", "_LINK_"):
        env.pop(key, None)
    flags = [compiler, "/nologo", "/c", "/std:c11", "/MT", "/O2", "/Gy", "/Brepro", "/Zl",
             "/W4", "/WX", "/DMK_CRYPTO", "/DMK_BLS", f"/I{SRC}", f"/I{prefix / 'include'}"]
    # MSVC records its object directory even without debug information.
    # Exclusive creation prevents concurrent stages from sharing outputs.
    work = prefix / "bridge-build"
    work.mkdir()
    try:
        for unit in ("crypto", "tls", "bridge"):
            subprocess.run([*flags, f"/Fo{unit}.obj", WINDOWS / f"{unit}.c"],
                           cwd=work, env=env, check=True, timeout=180)
        for unit in ("crypto", "tls", "bridge"):
            obj, installed = work / f"{unit}.obj", prefix / "lib" / f"{unit}.obj"
            if check:
                if obj.read_bytes() != installed.read_bytes():
                    raise ValueError(f"bridge rebuild differs at {installed}")
            else:
                obj.replace(installed)
        record = inventory(arch, prefix)
        if check:
            if record != (prefix / "provider.lock").read_bytes():
                raise ValueError("provider inventory changed")
        else:
            (work / "provider.lock").write_bytes(record)
            (work / "provider.lock").replace(prefix / "provider.lock")
    finally:
        if work.resolve() != prefix.resolve() / "bridge-build" or work.is_symlink():
            raise ValueError(f"unexpected bridge build path: {work}")
        shutil.rmtree(work)
    print(f"{arch} provider {tool(record)}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--architecture", required=True, choices=("x86_64", "aarch64"))
    parser.add_argument("--cross-tools", type=Path, help="matching VC/Tools/MSVC/<version> cross tools")
    parser.add_argument("--check", action="store_true", help="rebuild and compare the installed objects and lock")
    args = parser.parse_args()
    stage(args.architecture, ROOT / "target/windows-crypto" / args.architecture, args.cross_tools, args.check)
