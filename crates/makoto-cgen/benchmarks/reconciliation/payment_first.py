#!/usr/bin/env python3
"""Generate the payment-first experiment, measure it or replay its matched Rust control."""
import argparse
import json
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory

import valid_first
import valid_first_rust as matched
from core_binding import encoded, run_checker

SOURCES = {
    **valid_first.SOURCES,
    valid_first.SOURCE: "ea6f194422d8c05b4be8841ad4995e7cf283f4fe6dfb18f4fe4714e7f4286bea",
}
BUILD = matched.Build(
    source="7a069c52271b88d3741a6cf41e6efbc6a1018fd22352c89464aac1f9828b0b44",
    obj="b306324dfafc4ae93491defdf9dadf3491eb4d15047656c4094c1d1a06b774de",
    batch="7ad0eb7915a529374aa2e46547edee2d56fe479d8a5eeaac6c41d181a68e15ef",
    rust={
        "slices": "61cab03f2d3a99a03d49968aae2b40a84bee148a7b543d1cac6361e6ad2a603d",
        "chain": "ac273b9ac98a06e59c82e349aaf99199c4a703dda1d494079e4b341b23028ea9",
    },
    text={
        "slices": "d7b694a08b99edcdb2cced8f93935e29eb5c06ac350a2683cfd87eb7b37623f2",
        "chain": "0c0080893eb2a7b0e10594e41713dd76b6fbe50dd73d5ebe370fc2b75bb3a4ba",
        "threshold": "c774c1bf29a6f9e335d43f8fcee98dea92c74d86523855a423ab779d0c064fbf",
        "edge": "f089cfc06bd3c7da93d33b5e03ebf7a3a33eddef966346d90a921b898b2fab91",
    },
)


def prepare(base, dest):
    with TemporaryDirectory() as tmp:
        package = Path(tmp) / "package"
        valid_first.prepare(base, package)
        path = package / valid_first.SOURCE
        text = path.read_text()
        start = text.index("    if payment != pay {", text.index("fn record_mixed("))
        end = text.index("    let paid:", start)
        text = text[:start] + """    let valid = if payment { pay } else { maint };
    if !valid {
        return reason;
    }
""" + text[end:]
        start = text.index("    if k == 0 {", text.index("fn record_room("))
        end = text.index("\n}", start)
        body = Path(__file__).with_suffix(".mkt").read_text().rstrip()
        path.write_text(text[:start] + body + text[end:])
        matched.require(matched.mixes.digest(path) == SOURCES[valid_first.SOURCE], "changed kernel")
        shutil.copytree(package, dest)


def compare(first, repeat, build=BUILD, *, exclude=()):
    seen = set()
    reports = [matched.replay(root, build, seen=seen) for root in (first, repeat)]
    # Compare the complete ordered paired clocks, including the slow samples.
    clocks = encoded([list(seen), list(exclude)])
    counts = json.loads(run_checker("reconciliation/payment_links", ["blocks"], [clocks]))
    runs = [r for report in reports for r in report["runs"].values()]
    names = list(runs[0]["tests"])
    matched.require(all(list(r["tests"]) == names for r in runs),
                    "incomplete matched comparison")
    return {
        **counts,
        "wall_passes": sum(report["wall_passes"] for report in reports),
        "workloads": {k: matched.valid.ranges([r["tests"][k] for r in runs]) for k in names},
        "archives": reports,
    }


def main(prepare_package=prepare, build=BUILD, description=__doc__):
    p = argparse.ArgumentParser(description=description)
    action = p.add_mutually_exclusive_group(required=True)
    action.add_argument("--prepare", type=Path, help="fresh package directory")
    action.add_argument("--measure", type=Path, help="fresh measurement directory")
    action.add_argument("--replay", type=Path, help="existing matched study")
    p.add_argument("--base", type=Path, help="delta archive for prepare, valid-first for measure")
    p.add_argument("--kernel", type=Path, help="C file emitted from the selected release")
    p.add_argument("--repeat-archive", type=Path, help="second study for joint replay")
    p.add_argument("--require-faster", action="store_true",
                   help="exit 2 if any elapsed block misses, including the repeat archive")
    args = p.parse_args()
    if args.prepare and args.require_faster:
        p.error("--require-faster needs a measurement or replay")
    if bool(args.base) != bool(args.prepare or args.measure) or bool(args.kernel) != bool(args.measure):
        p.error("use --prepare with --base, --measure with --base and --kernel, or --replay alone")
    if args.repeat_archive and not args.replay:
        p.error("--repeat-archive requires --replay")
    if args.prepare:
        prepare_package(args.base, args.prepare)
        return
    if args.measure:
        matched.measure(args.measure, args.base, build, args.kernel)
    result = (compare(args.replay, args.repeat_archive, build) if args.repeat_archive
              else matched.replay(args.measure or args.replay, build))
    print(json.dumps(result, indent=2))
    if (args.measure or args.require_faster) and result["wall_passes"] != result["unique_blocks"]:
        raise SystemExit(2)


def observations(args):
    """Expose the reference clocks or one matched image to the native study."""
    import collected
    import leading
    import residual

    action, name, path, *options = args
    build = {"valid-first": matched.ORIGINAL, "payment-first": BUILD,
             "residual": residual.BUILD, "leading": leading.BUILD, "collected": collected.BUILD}[name]
    root = Path(path)
    if action == "image":
        return dict(image=matched.image(root, build), text=build.text[root.name], rust=BUILD.rust[root.name])
    blocks = json.loads(Path(options[0]).read_bytes())["clocks"] if options else []
    if action == "paired":
        return compare(root, Path(options[1]), build, exclude=blocks)
    seen = {tuple(map(tuple, block)) for block in blocks}
    report = matched.replay(root, build, seen=seen)
    return dict(report=report, clocks=sorted(seen))


if __name__ == "__main__":
    if sys.argv[1:2] == ["--observations"]:
        print(json.dumps(observations(sys.argv[2:]), allow_nan=False))
    else:
        main()
