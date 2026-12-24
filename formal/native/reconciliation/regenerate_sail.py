#!/usr/bin/env python3
"""Run the pinned Arm C recipe with a local Sail compiler and fresh inputs.

Only the compiler, its plugins and the solver are executables supplied by the
caller. No snapshot, cached query answers or previous build tree is used.
"""
import argparse
import hashlib
import io
import json
import os
from pathlib import Path
import re
import subprocess
import tarfile

if __package__:
    from . import sail_preflight as pin
else:
    import sail_preflight as pin


def digest(data):
    return hashlib.sha256(data).hexdigest()


def file_sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def stage_library(archive, folder):
    """Materialize only regular files under lib/ in the authenticated release."""
    commit, release = pin.SAIL["0.19"]
    raw = pin.read(archive, 32 << 20, release)
    prefix = "sail-0.19/lib/"
    hashes = {}
    with tarfile.open(fileobj=io.BytesIO(raw), mode="r|bz2") as src:
        for item in src:
            if not item.name.startswith(prefix) or item.isdir():
                continue
            rel = item.name[len(prefix):]
            pin.check(item.isfile() and 0 <= item.size <= 4 << 20 and rel not in hashes
                      and not Path(rel).is_absolute() and ".." not in Path(rel).parts,
                      "invalid library file")
            data = src.extractfile(item).read()
            pin.check(len(data) == item.size, "short library file")
            dest = folder/rel
            dest.parent.mkdir(exist_ok=True, parents=True)
            with dest.open("xb") as out:
                out.write(data)
            hashes[rel] = digest(data)
    pin.check(pin.TRANSLATION in hashes, "missing translation interface")
    return {"version": "0.19", "commit": commit, "archive": release, "library": hashes}


def stage_arm(src, root):
    info, _, _ = pin.arm(src, "new")
    src = src.parent if src.name == "src" else src
    (root/"src").mkdir(parents=True)
    for name, sha in [("Makefile", info["makefile_sha256"]), *info["inputs"]]:
        data = pin.read(src/name, 12 << 20, sha)
        with (root/name).open("xb") as out:
            out.write(data)
    (root/"c").mkdir()
    pin.check(pin.arm(root, "new")[0] == info, "changed Arm copy")
    return info


def files(folder):
    return {f.relative_to(folder).as_posix(): file_sha(f)
            for f in sorted(folder.rglob("*")) if f.is_file()}


def write(path, obj):
    with path.open("x", encoding="utf-8") as f:
        json.dump(obj, f, indent=2, sort_keys=True)
        f.write("\n")


def prepare(args):
    out = args.out.resolve()
    out.mkdir()
    root = out/"arm-v9.4-a"
    arm = stage_arm(args.arm, root)
    release = stage_library(args.release, out/"lib")
    pin.check(set(arm["direct_includes"]) <= release["library"].keys(), "missing library")
    pin.check(not any((p/"sail_config.json").exists() for p in (root, *root.parents)),
              "implicit Sail config in ancestor directory")
    return root, arm, release


def recipe(arm, *, no_constant_fold=False):
    command = arm["commands"][1].split()
    pin.check(command[:7] == ["sail", "-dprofile", "-verbose", "1", "-memo_z3", "-c", "-O"]
              and command[-2:] == ["-o", "c/armv9"], "wrong C target")
    pin.check(command.count("-Oconstant_fold") == 1, "unsupported Arm recipe")
    if no_constant_fold:
        command.remove("-Oconstant_fold")
    return command


def build(args):
    tools = {name: getattr(args, name).resolve(strict=True) for name in ("sail", "z3")}
    root, arm, release = prepare(args)
    out = root.parent
    for sub in ("plugins", "tools", "tmp", "home"):
        (out/sub).mkdir()
    (out/"tools/z3").symlink_to(tools["z3"])
    # Even a C build reads $option directives registered by other backends.
    for kind in ("c", "coq", "doc", "latex", "lean", "lem", "ocaml", "output", "smt", "sv"):
        name = f"sail_plugin_{kind}.cmxs"
        tools[name] = (args.plugins/name).resolve(strict=True)
        (out/"plugins"/name).symlink_to(tools[name])
    env = dict(PATH=str(out/"tools")+os.pathsep+os.defpath, HOME=str(out/"home"),
               TMPDIR=str(out/"tmp"), SAIL_DIR=str(out), SAIL_PLUGIN_DIR=str(out/"plugins"),
               LC_ALL="C")
    def query(*command):
        return subprocess.check_output(command, text=True, cwd=root, env=env).strip()

    def hashes():
        return {k: file_sha(v) for k, v in tools.items()}

    toolchain = hashes()
    version = query(tools["sail"], "-version")
    pin.check(re.match(r"^Sail 0\.19\.0\b", version), "wrong Sail compiler "+version)
    pin.check(Path(query(tools["sail"], "-dir")).resolve() == out, "wrong Sail library")
    solver = query("z3", "--version")
    pin.check(solver.startswith("Z3 version "), "wrong solver")
    command = recipe(arm, no_constant_fold=getattr(args, "no_constant_fold", False))
    pin.check(not (root/"z3_problems").exists() and not any((root/"c").iterdir()),
              "nonempty build cache")
    info = dict(arm=arm, release=release, tools=toolchain, version=version, solver=solver,
                command=command, empty_initial_cache=True)
    write(out/"inputs.json", info)
    print(version, solver, flush=True)
    print(" ".join(command), flush=True)
    with (out/"build.log").open("xb") as log:
        proc = subprocess.run([tools["sail"], *command[1:]], cwd=root, env=env,
                              stdout=log, stderr=subprocess.STDOUT)
    pin.check(proc.returncode == 0, f"Sail exited with {proc.returncode}, see build.log")
    pin.check(hashes() == toolchain and files(out/"lib") == release["library"]
              and pin.arm(root, "new")[0] == arm, "build inputs changed")
    path = root/"c/armv9.c"
    data = pin.read(path, 512 << 20)
    pin.check(b'#include "sail.h"' in data and b"step_model(" in data and
              b"Branchtypetaken" in data, "incomplete model")
    result = dict(inputs_sha256=file_sha(out/"inputs.json"), build_log_sha256=file_sha(out/"build.log"),
                  output_sha256=digest(data), output_bytes=len(data))
    write(out/"generation.json", result)
    print(result["output_sha256"], path)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("arm", "release", "sail", "plugins", "z3", "out"):
        p.add_argument("--"+name, required=True, type=Path)
    p.add_argument("--no-constant-fold", action="store_true",
                   help="comparison build only, omit the Arm recipe's constant folding pass")
    build(p.parse_args())


if __name__ == "__main__":
    main()
