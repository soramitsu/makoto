#!/usr/bin/env python3
"""Exercise the bounded caller against one deliberate change at a time.

Operate on trusted, temporary copies. The same generated C object backs
every control. No unsafe pointer or out-of-bounds test is required.
"""
import argparse
from copy import deepcopy
import json
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

import projection as study


# Every altered program must still compile, return normally and exhibit
# its particular wrong result. The first failing receipt is number five.
VARIANTS = {
    "local_index": ("lo + accepted, code", "accepted, code", (1, 3, 8, 5)),
    "credited_refusal": ("lo + accepted, code", "lo + accepted + 1, code", (6, 3, 8, 5)),
    "lost_code": ("lo + accepted, code", "lo + accepted, 0", (5, 0, 8, 5)),
    "stale_column": ("c.assessed_fee.clear();", "", (4, 7, 8, 4)),
    "later_read": ("return Ok((lo + accepted, code));",
                   "if hi < len { drop(get(hi)); } return Ok((lo + accepted, code));", (5, 3, 9, 5)),
    "reversed": ("for i in lo..hi", "for i in (lo..hi).rev()", (6, 3, 8, 6)),
}

DRIVER = '''#![allow(dead_code)]
#[path = "."]
mod check {
    include!("selfcheck.rs");
    @MODULES@
    macro_rules! test {
        ($name:ident) => {{
            let mut t = ffi::Totals::default();
            let mut r = Rng(1);
            let mut reads = 0;
            let (k,code) = $name::record(&mut t, 9, 4, |i| {
                reads += 1;
                let mut receipt = r.payment(10, 1);
                if i == 5 { receipt.payment_count = 0; }
                receipt
            }).unwrap();
            let p = t.payment_receipts;
            assert_eq!(mk_sums(&t), (0,0,0,0,p,p as u128,10*p as u128));
            println!("{} {k} {code} {reads} {p}", stringify!($name));
        }};
    }
    pub fn run() {
        @CASES@
    }
}
fn main() { check::run(); }
'''


def execution(run, work):
    files = study.sources(run)
    source = files["projection.rs"].decode()
    for name in ("selfcheck.rs", "oracles.rs", "timing.rs", "kernel.c", "projection.rs"):
        (work / name).write_bytes(files[name])
    for name, (old, new, _) in VARIANTS.items():
        study.require(source.count(old) == 1, "missing mutation site " + name)
        (work / (name + ".rs")).write_text(source.replace(old, new))
    expected = {"projection": (5, 3, 8, 5), **{n: v[2] for n, v in VARIANTS.items()}}
    driver = DRIVER.replace("@MODULES@", "\n".join(f"mod {n};" for n in expected))
    driver = driver.replace("@CASES@", "\n".join(f"test!({n});" for n in expected))
    (work / "cases.rs").write_text(driver)
    pins = study.toolchain()
    subprocess.run(["clang", *pins["cc_flags"], "-c", "kernel.c", "-o", "kernel.o"],
                   cwd=work, check=True)
    study.require(study.digest((work / "kernel.o").read_bytes()) == pins["kernel_object_sha256"],
                  "wrong object in projection controls")
    subprocess.run(["rustc", "--edition=2021", "-D", "warnings", "-C", "link-arg=kernel.o",
                    "cases.rs", "-o", "controls"], cwd=work, check=True)
    actual = subprocess.check_output([work / "controls"], text=True)
    lines = [" ".join(map(str, (name, *values))) for name, values in expected.items()]
    study.require(actual.splitlines() == lines, "unexpected caller control " + actual)
    return list(VARIANTS)


def offline(run, original, out):
    baseline, _ = study.replay(run, original, 40)
    shutil.copytree(original, out)
    path = out / "observation.json"
    rejected = []

    def check(label, reason):
        try:
            study.replay(run, out, 40)
        except ValueError as e:
            study.require(reason in str(e), "unexpected failure for " + label + ": " + str(e))
            rejected.append(label)
        else:
            raise ValueError("accepted " + label)

    for key in baseline:
        changed = deepcopy(baseline)
        del changed[key]
        path.write_bytes(study.encode(changed))
        check(key, "changed projection observation")
    path.write_bytes(study.encode(baseline))
    saved = (out / "cpu.csv").read_bytes()
    shutil.copyfile(out / "elapsed.csv", out / "cpu.csv")
    check("repeated clock", "reused clock")
    (out / "cpu.csv").write_bytes(saved)
    timing = out / "timings.json"
    saved = timing.read_bytes()
    timing.write_bytes(saved + b" ")
    check("noncanonical report", "different clock report")
    timing.write_bytes(saved)
    (out / "extra").touch()
    check("extra file", "wrong projection study inventory")
    (out / "extra").unlink()
    path.unlink()
    path.symlink_to((original / path.name).resolve())
    check("indirect observation", "indirect projection result")
    return rejected


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--run", required=True, type=Path)
    p.add_argument("--study", required=True, type=Path)
    args = p.parse_args()
    with TemporaryDirectory(prefix="projection-controls-") as folder:
        work = Path(folder)
        print(json.dumps({"reader_changes": offline(args.run, args.study, work / "copy"),
                          "caller_changes": execution(args.run, work)}, sort_keys=True, indent=2))
