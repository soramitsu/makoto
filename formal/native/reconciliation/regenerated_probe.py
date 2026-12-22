#!/usr/bin/env python3
"""Exercise reset, 29 entry steps and 1,308 branch inputs on a pinned C model."""
import argparse
import json
from pathlib import Path
import re
from struct import pack
import subprocess
from tempfile import TemporaryDirectory

if __package__:
    from . import branch_probe as probe, branch_helpers as helpers, regenerated_run as native
else:
    import branch_probe as probe
    import branch_helpers as helpers
    import regenerated_run as native

check, digest = native.check, native.digest


def request_bytes(bundle):
    _, full, requests = helpers.inputs(bundle)
    cases = list(probe.scenarios(requests))
    check(len({row[0] for row in cases}) == 116 and len(cases) == 1308 and
          sum(row[-1] for row in cases) == 633, "wrong case coverage")
    return probe.entry(full["SailPiece00"], requests)+b"".join(pack("<10Q", *row) for row in cases)


def verify(observed, current):
    start, last, mask, count = (9,5,0,0) if current else (0,0,0x1000003f,633)
    check(observed == dict(cases=1308, taken=633, initial=start, prefix_kind=last,
                           prefix_mask=mask, reset=True, different=count), "changed branch results")


def run(args, work):
    current = not args.old
    raw = request_bytes(args.bundle)
    model = native.load_model(args.model, current)
    lib = native.NEW_RUNTIME if current else native.sail.LIB
    for name, pin in lib.items():
        (work/name).write_bytes(native.pinned(args.runtime/name, 1 << 20, pin))
    enum, = re.findall(rb"^enum zBranchType \{ [^{}\n]+ \};", model, re.M)
    (work/"kind.h").write_bytes(enum+b"\n")
    (work/"arm_snapshot.h").write_text(native.sail.header(model))
    (work/"vector_sail.c").write_bytes((native.HERE/"vector_sail.c").read_bytes())
    (work/"probe.c").write_text(probe.PROBE)
    if args.trusted_object:
        path = args.trusted_object.resolve(strict=True)
        check(native.pinned(path.with_name("armv9.c"), 512 << 20, digest(model)) == model,
              "wrong model next to object")
        (work/"armv9.o").write_bytes(native.read(path, 512 << 20, "bad local object"))
    else:
        (work/"armv9.c").write_bytes(model)
        native.compile_model(work, args.gmp)
    cmd = native.flags(args.gmp)+["-O2", "-DALIGNED="+str(int(current)), "-o", "probe",
                                  "probe.c", "armv9.o", *sorted(k for k in lib if k.endswith(".c")),
                                  "-L", str(args.gmp.resolve()/"lib"), "-lgmp", "-lz"]
    subprocess.run(cmd, check=True, cwd=work)
    out = json.loads(subprocess.check_output([work/"probe"], input=raw, cwd=work))
    verify(out, current)
    return dict(observed=out, model=digest(model), runtime=lib, requests=digest(raw),
                trusted_object=bool(args.trusted_object), object=digest((work/"armv9.o").read_bytes()),
                probe=digest(probe.PROBE.encode()), adapter=digest((work/"vector_sail.c").read_bytes()))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("bundle", "model", "runtime", "gmp", "out"):
        p.add_argument("--"+name, required=True, type=Path)
    p.add_argument("--old", action="store_true", help="read the compressed baseline snapshot")
    p.add_argument("--trusted-object", type=Path, help="reuse an explicitly trusted local compilation")
    args = p.parse_args()
    if args.out.exists():
        p.error("choose a fresh report path")
    with TemporaryDirectory(prefix="branch-probe-") as tmp:
        report = run(args, Path(tmp).resolve())
    with args.out.open("x") as f:
        json.dump(report, f, sort_keys=True, indent=2)
        f.write("\n")
    print(report["model"], report["observed"])


if __name__ == "__main__":
    main()
