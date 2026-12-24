#!/usr/bin/env python3
"""Exercise the three branch profiling helper entry points on a pinned C model."""
import argparse
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

if __package__:
    from . import regenerated_run as native
else:
    import regenerated_run as native

check, digest = native.check, native.digest
REGISTERS = ("BRBFCR_EL1", "MDCR_EL3", "PMBLIMITR_EL1", "PMSIDR_EL1")
BASELINE = [0, 0x10000000, 0, 0x103604F]


# The same seven complete bodies back BranchProfileBits in both pinned
# runtimes. This comparison binds the reviewed code to the probe.
RUNTIME_BITS = "3509ba6f93518d5ae3a76eaecf585b40898b78ec9400cdf169d5f9aeea1d8d14"


def runtime_bits(raw):
    blocks = []
    for key in (b"void RECREATE(lbits)", b"void RECREATE(sail_int)", b"fbits safe_rshift",
                b"void CONVERT_OF(lbits, fbits)", b"void length_lbits", b"void zeros", b"bool eq_bits"):
        start = b"\n"+key+b"("
        check(raw.count(start) == 1, "ambiguous runtime helper "+key.decode())
        i = raw.index(start)+1
        blocks.append(raw[i:raw.index(b"\n}", i)+2])
    check(digest(b"\n\n".join(blocks)) == RUNTIME_BITS, "different conversion or IsZero runtime")


def unique(entries):
    fields = dict(entries)
    check(len(fields) == len(entries), "duplicate profile report key")
    return fields


def verify(observed, current):
    check(set(observed) == {*REGISTERS, "cases", "changes"}, "unexpected profile observations")
    words = [observed[k] for k in REGISTERS]
    check(all(type(x) is int and 0 <= x < 2**64 for x in words), "invalid control register")
    pause, mdcr, limit, _ = words
    check(not ((pause >> 7) & 1 or (mdcr >> 32) & 3 or limit & 1), "outside EL0 guard profile")
    check(current or words == BASELINE, "changed archived boot inputs")
    for key, expected in (("cases", [320, 768, 768]), ("changes", [160, 192, 192])):
        row = observed[key]
        check(row == expected and all(type(v) is int for v in row), "changed disabled-path effects")


def sources(model, current, runtime):
    lib = native.NEW_RUNTIME if current else native.sail.LIB
    files = {k: native.pinned(runtime/k, 1 << 20, pin) for k, pin in lib.items()}
    runtime_bits(files["sail.c"])
    for reg in REGISTERS:
        declaration = "struct z"+reg+"_Type {uint64_t zbits;};"
        check(model.count(declaration.encode()) == 1, "different register type "+reg)
    enum, = re.findall(rb"^enum zBranchType \{ [^{}\n]+ \};", model, re.M)
    files["kind.h"] = enum+b"\n"
    files["arm_snapshot.h"] = native.sail.header(model).encode()
    for name in ("vector_sail.c", "branch_profile_probe.c"):
        files[name] = native.read(native.HERE/name, 1 << 20, "missing "+name)
    return files


def run(args, work):
    current = not args.old
    model = native.load_model(args.model, current)
    files = sources(model, current, args.runtime)
    inputs = dict(model=digest(model), sources={name: digest(raw) for name, raw in files.items()})
    if args.check_report:
        report = json.loads(native.read(args.check_report, 1 << 20, "bad report"), object_pairs_hook=unique)
        check(set(report) == {*inputs, "trusted_object", "object", "observed"}, "different profile report")
        check(all(report[k] == value for k, value in inputs.items()), "different model or probe inputs")
        check(type(report["trusted_object"]) is bool and re.fullmatch("[a-f0-9]{64}", report["object"]),
              "invalid object metadata")
        verify(report["observed"], current)
        return report
    for name, data in files.items():
        (work/name).write_bytes(data)
    if args.trusted_object:
        path = args.trusted_object.resolve(strict=True)
        check(native.pinned(path.with_name("armv9.c"), 512 << 20, digest(model)) == model, "wrong sibling model")
        (work/"armv9.o").write_bytes(native.read(path, 512 << 20, "bad local object"))
    else:
        (work/"armv9.c").write_bytes(model)
        native.compile_model(work, args.gmp)
    cmd = native.flags(args.gmp)+["-O2", "-o", "profile-probe", "branch_profile_probe.c", "armv9.o",
        *sorted(k for k in files if k.endswith(".c") and k not in ("vector_sail.c", "branch_profile_probe.c")),
        "-L", str(args.gmp.resolve()/"lib"), "-lgmp", "-lz"]
    subprocess.run(cmd, check=True, cwd=work)
    out = json.loads(subprocess.check_output([work/"profile-probe"], cwd=work), object_pairs_hook=unique)
    verify(out, current)
    return dict(inputs, observed=out, trusted_object=bool(args.trusted_object),
                object=digest((work/"armv9.o").read_bytes()))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--old", action="store_true", help="read the original compressed snapshot")
    for name in ("model", "runtime"):
        parser.add_argument("--"+name, type=Path, required=True)
    parser.add_argument("--gmp", type=Path)
    parser.add_argument("--trusted-object", type=Path, help="trust a local object adjacent to its armv9.c")
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--out", type=Path)
    group.add_argument("--check-report", type=Path)
    args = parser.parse_args()
    if args.out and (args.out.exists() or not args.gmp):
        parser.error("provide --gmp and a new report path")
    if args.check_report and args.trusted_object:
        parser.error("object reuse only applies to a fresh run")
    with TemporaryDirectory(prefix="profile-probe-") as tmp:
        report = run(args, Path(tmp).resolve())
    if args.out:
        with args.out.open("x") as f:
            json.dump(report, f, sort_keys=True, indent=2)
            f.write("\n")
    print("Checked" if args.check_report else "Observed", report["observed"])


if __name__ == "__main__":
    main()
