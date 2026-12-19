"""Reject a three-hop model, then fit and time four rounds of message passing."""
import argparse
import json
import subprocess
from pathlib import Path
from runpy import run_path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
helpers = run_path(str(HERE.parent / "learn-shapes" / "benchmark.py"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kamotsu", default="kamotsu")
    parser.add_argument("--report", type=Path, help="save the fit and paired timing samples")
    args = parser.parse_args()
    item, target = "relay::signal", "relay::preview"
    flags = ["--architecture", "gnn", "--inputs", HERE / "graphs.json",
             "--max-error", "0", "--selection", "native"]
    with TemporaryDirectory() as temp:
        short, out = Path(temp) / "three", Path(temp) / "four"
        run = subprocess.run([args.kamotsu, "--package", HERE, "learn", "--item", item,
                              "--as", target, *flags, "--hops", "3", "--out", short],
                             capture_output=True, text=True)
        if run.returncode != 1 or "K0603" not in run.stdout + run.stderr or short.exists():
            raise ValueError("expected the three-hop fit to fail the zero-error budget")
        fit, _ = helpers["learn"](args.kamotsu, HERE, out, item, target, *flags, "--hops", "4")
        if fit["model"]["hops"] != 4 or fit["validation"]["exact"] != 12:
            raise ValueError("expected a four-layer fit matching every graph")
        helpers["check_selection"](fit, item, "gnn", 0)

        # An admitted example only states an allowed result. Require the
        # interpreter to return that result and the native code to agree.
        lines = subprocess.check_output([args.kamotsu, "--message-format", "json",
                                         "--package", out, "test", "--native"], text=True)
        cases = [r for r in map(json.loads, lines.splitlines()) if r["kind"] == "example"]
        actual = {r["name"] for r in cases if r.get("stated_outcome_matches") is True}
        native = {r["name"] for r in cases if r["mode"] == "native" and r["passed"] and not r["skipped"]}
        if len(actual & native) != 5 or len(native) != 7:
            raise ValueError("native or interpreter output differed on the relay examples")
        print("All seven native examples passed, including four unseen preview outputs.")
        if args.report:
            args.report.write_text(json.dumps(fit, indent=2) + "\n")


if __name__ == "__main__":
    main()
