#!/usr/bin/env python3
"""Exercise checked and wrapping payment products in the self-hosted Makoto compiler."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT / "scripts"))
from service_releases import private_compiler

MAX = (1 << 64) - 1


def expect(ok, details):
    if not ok:
        raise RuntimeError(details)


def check_makoto(tool, work):
    package = work / "settlement"
    shutil.copytree(ROOT / "examples/0.2/settlement", package, ignore=shutil.ignore_patterns("target", "Kamotsu.lock"))
    source = package / "src/main.mkt"
    text = source.read_text()
    expression = "(unit_price as u128) * (quantity as u128)"
    expect(text.count(expression) == 1, "settlement expression changed")
    compiler = [tool, "--message-format", "json"]
    for command in ("check", "run"):
        subprocess.run([*compiler, command], cwd=package, stdout=subprocess.DEVNULL, check=True)
    source.write_text(text.replace(expression, "(unit_price * quantity) as u128"))
    # Exercise the arithmetic refusal on this disposable mutation. A missing
    # review would stop the command before it reaches the proof obligation.
    help_text = subprocess.run([tool, "--help"], cwd=package, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, check=True).stdout
    local = ["--unreviewed"] if b"--unreviewed" in help_text else []
    for command, code in [(["check"], "K0208"), (["build", "--release", *local], "K0301")]:
        result = subprocess.run([*compiler, *command], cwd=package, capture_output=True, text=True)
        records = [json.loads(line) for line in result.stdout.splitlines()]
        errors = [r for r in records if r.get("severity") == "error"]
        expect(result.returncode == 1 and any(r["code"] == code for r in errors), result)
        expect(any(r["code"] == "K0201" and "main::total#" in r["message"]
                   and ".overflow." in r["message"] for r in errors), errors)
    expect(not (package / "target/release").exists(), "published a rejected release")
    print("Makoto 0.2  widened product passed, narrow product refused at check and release")


def build_control(seed, work):
    generated = work / "control.c"
    binary = work / "control"
    with (HERE / "control.mkt").open("rb") as source, generated.open("wb") as output:
        subprocess.run([seed], stdin=source, stdout=output, check=True)
    subprocess.run([os.environ.get("CC", "cc"), "-std=c11", "-O2", "-Werror=return-type",
                    generated, "-o", binary], check=True)
    return binary


def check_control(binary, narrow, wrapping):
    options = (["--narrow"] if narrow else []) + (["--wrapping"] if wrapping else [])
    expect(subprocess.check_output([binary, "42", "3", *options], text=True) == "126\n", "small product")
    result = subprocess.run([binary, str(MAX), str(MAX), *options], capture_output=True, text=True)
    if narrow and not wrapping:
        expect(result.returncode == 101 and not result.stdout and
               "Makoto runtime check failed" in result.stderr, result)
        outcome = "runtime check failed"
    else:
        # This reference uses independent, arbitrary-precision integer arithmetic.
        expected = (MAX * MAX) & MAX if narrow else MAX * MAX
        expect(result.returncode == 0 and result.stdout == f"{expected}\n", result)
        outcome = f"returned {expected}"
    width = "narrow" if narrow else "widened"
    policy = "wrapping" if wrapping else "checked"
    print(f"Makoto runtime  {width} {policy} product, {outcome}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=Path, default=ROOT / "target/toolchain/makoto-seed",
                        help="self-hosted Makoto compiler")
    parser.add_argument("--tool", type=Path, help="also run legacy source-proof tests with this Kamotsu executable")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="makoto-settlement-") as tmp:
        work = Path(tmp)
        binary = build_control(args.seed, work)
        for narrow in (False, True):
            for wrapping in (False, True):
                check_control(binary, narrow, wrapping)
        if args.tool is not None:
            tool = private_compiler(args.tool, work)
            subprocess.run([tool, "--version"], check=True)
            check_makoto(tool, work)
        else:
            print("Legacy source-proof checks were not run. Supply --tool to include them.")


if __name__ == "__main__":
    main()
