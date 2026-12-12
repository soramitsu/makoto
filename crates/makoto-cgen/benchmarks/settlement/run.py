#!/usr/bin/env python3
"""Test one width mistake against two Rust overflow policies and a Makoto source proof."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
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


def check_rust(work, checks, narrow):
    binary = work / "control"
    flags = ["--cfg", "narrow_product"] if narrow else []
    subprocess.run(["rustc", "--edition=2021", "-O", "-C", f"overflow-checks={checks}",
                    *flags, HERE / "control.rs", "-o", binary], check=True)
    # Both implementations must accept a small payment first.
    expect(subprocess.check_output([binary, "42", "3"], text=True).strip() == "126", "small product")
    result = subprocess.run([binary, str(MAX), str(MAX)], capture_output=True, text=True)
    if narrow and checks == "yes":
        expect(result.returncode != 0 and "overflow" in result.stderr, result)
        outcome = "panic during multiplication"
    else:
        expected = (MAX * MAX) & MAX if narrow else MAX * MAX
        expect(result.returncode == 0 and result.stdout.strip() == str(expected), result)
        outcome = f"returned {expected}"
    width = "narrow" if narrow else "widened"
    print(f"Rust -O  {width} product compiled with overflow-checks={checks}, {outcome}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tool", type=Path, default=ROOT / "target/release/kamotsu")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="makoto-settlement-") as tmp:
        work = Path(tmp)
        tool = Path(shutil.copy2(args.tool, work))
        subprocess.run([tool, "--version"], check=True)
        subprocess.run(["rustc", "--version"], check=True)
        check_makoto(tool, work)
        for narrow in (False, True):
            for checks in ("yes", "no"):
                check_rust(work, checks, narrow)


if __name__ == "__main__":
    main()
