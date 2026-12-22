"""Rebuild only the three pinned Arm objects for register and barrier replay."""
import argparse
from pathlib import Path
import subprocess

import register_access as audit


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("packet","arm","out","gmp"):
        p.add_argument("--"+name,type=Path,required=True)
    p.add_argument("--clang",type=Path,default=Path("/usr/bin/clang"))
    args = p.parse_args()
    root = args.out.resolve()
    root.mkdir()
    lib = root/"lib"
    audit.gen.stage_library(args.packet/"inputs/releases/sail-0.19.tbz",lib)
    for kind,pin in audit.MODELS.items():
        src = (args.packet/"toolchain/arm-v9.4-a/armv9.c" if kind == "stock" else
               args.arm/"compiler"/kind/"arm-v9.4-a/c/armv9.c")
        folder = root/kind
        folder.mkdir()
        for name,expected in audit.barrier.boot.reset.NEW_RUNTIME.items():
            if name.endswith(".h"):
                (folder/name).write_bytes(audit.read(lib/name, 1<<20, expected))
        (folder/"armv9.c").write_bytes(audit.read(src,512<<20,pin))
        subprocess.run([args.clang.resolve(),"-I",args.gmp.resolve()/"include","-DHAVE_SETCONFIG",
                        "-O0","-w","-Dmain=armv9main","-c","armv9.c"],cwd=folder,check=True)
        actual = audit.gen.file_sha(folder/"armv9.o")
        audit.check(actual == audit.trials.OBJECTS[kind], "different "+kind+" object "+actual)
        print(kind,actual,flush=True)


if __name__ == "__main__":
    main()
