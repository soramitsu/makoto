#!/usr/bin/env python3
"""Compare the original Rust loop, its headroom variant and the archived Makoto object.

Run python3.12 -OB room_controls.py ARCHIVE [--room] [--out NEW_DIRECTORY].
"""

import argparse
import json
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

import mixes


EXPECTED = "4674 batches, 3742517 accepted rows, outcomes 0..6 [3431, 28, 28, 28, 544, 587, 28]\n"


def driver(base):
    # Rename both original functions, including the call inside ref_record.
    # This keeps the original validation order independent of the new shortcut.
    original = (base / "selfcheck.rs").read_text()
    start = original.index("fn ref_code(")
    end = original.index("\n}\n", original.index("fn ref_record(", start)) + 2
    functions = original[start:end].replace("ref_code(", "original_code(")
    functions = functions.replace("fn ref_record(", "fn original_record(")
    template = (mixes.HERE / "room_checks.rs.in").read_text()
    return template.replace("@ORIGINAL@", functions)


def run(base, fixture, out, *, reference=mixes.HEADROOM):
    body = mixes.check_inputs(base, fixture)
    (out / "main.rs").write_text(driver(base))
    (out / "selfcheck.rs").write_bytes(mixes.matching_reference(base, reference))
    for name in ("kernel.o", "oracles.rs", "timing.rs"):
        shutil.copyfile(base / name, out / name)
        mixes.require(mixes.digest(out / name) == fixture.inputs[name], "changed input " + name)

    # Reuse the archived C object and benchmark Rust flags. The driver compares
    # every status, accepted length and complete tuple without any timings.
    _, command = mixes.compile_commands(True)
    subprocess.run(command, cwd=out, check=True)
    mixes.require(mixes.arm.linked(out / "measure") == body, "changed linked batch instructions")
    result = subprocess.check_output(["./measure"], cwd=out, text=True)
    mixes.require(result == EXPECTED, "changed headroom case counts")
    print(result, end="")
    (out / "results.log").write_text(result)
    mixes.write(out / "manifest.json", {
        "baseline": fixture.image, "linked_sha256": fixture.body,
        "reference": mixes.SOURCES["selfcheck.rs"], "headroom": reference,
        "compiler": subprocess.check_output(["rustc", "--version"], text=True).strip(),
        "command": command,
        "files": {p.name: mixes.digest(p) for p in sorted(out.iterdir()) if p.is_file()},
    })


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline", type=Path, help="primary payment or headroom archive")
    parser.add_argument("--room", action="store_true", help="use the headroom Makoto fixture")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--observe", action="store_true", help=argparse.SUPPRESS)
    mode.add_argument("--out", type=Path, help="retain inputs, executable and results in a new directory")
    args = parser.parse_args()
    if args.observe:
        print(json.dumps(dict(driver=driver(args.baseline), expected=EXPECTED)))
        return
    fixture = (mixes.room_fixture if args.room else mixes.pay_fixture)(args.baseline)
    if args.out:
        args.out.mkdir()
        run(args.baseline, fixture, args.out)
    else:
        with TemporaryDirectory() as tmp:
            run(args.baseline, fixture, Path(tmp))


if __name__ == "__main__":
    main()
