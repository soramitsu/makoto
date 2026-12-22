"""Learn a stopping function across the byte boundary and time native graph inference."""
from pathlib import Path
from runpy import run_path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
function = run_path(str(HERE / "function.py"))
# Use exactly the same graph cases and oracle as the supplied-guard baseline.
reference = run_path(str(HERE.parent / "learn-custom-stop" / "benchmark.py"))
stream = reference["stream"]


def main():
    args = function["options"](__doc__)
    with TemporaryDirectory() as tmp:
        out = Path(tmp) / "fitted"
        report = function["prepare"](args, HERE, out, "flow::incoming", "flow::amounts",
                                     1, stream["sequence"]["enumerate_domain"], reference["length"])
        pair = stream["functions"](args.makotoc, out)
        inputs = reference["check_pairs"](pair)
        boundaries = reference["check_boundaries"](pair)
        invalid = stream["fallback"](pair)
        workloads = [reference["workload"](pair, args.trials, *shape) for shape in reference["SHAPES"]]
    function["save"](args, stream["FLAGS"], report, workloads, sender_pairs=inputs,
                     boundary_checks=boundaries, fallback_checks=invalid)


if __name__ == "__main__":
    main()
