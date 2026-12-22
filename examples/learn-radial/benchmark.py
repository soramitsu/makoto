"""Learn four radial classifiers, then check their native output on all byte pairs."""

import argparse
import ctypes as c
import json
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
DOMAIN = 256 * 256


# Independent integer formulas for the audit after training. Each radius
# belongs to the lower interval. Python integers also avoid any narrowing.
def shells(x, y):
    score = (x - 136) ** 2 + (y - 122) ** 2
    return 28**2 < score <= 62**2 or score > 97**2


FORMULAS = {
    "ring": lambda x, y: 34**2 < (x - 113) ** 2 + (y - 131) ** 2 <= 83**2,
    "quartic": lambda x, y: (x - 142) ** 4 + (y - 117) ** 4 > 69**4,
    "frame": lambda x, y: 42**4 < (x - 104) ** 4 + (y - 142) ** 4 <= 88**4,
    "shells": shells,
}


def command(kamotsu, module, probes, output):
    return [
        kamotsu,
        "--package",
        HERE,
        "learn",
        "--item",
        f"{module}::classify",
        "--as",
        f"{module}::preview",
        "--architecture",
        "radial",
        "--selection",
        "static",
        "--max-error",
        "0",
        "--probes",
        str(probes),
        "--out",
        output,
    ]


def reject_underfit(kamotsu, output):
    run = subprocess.run(
        command(kamotsu, "quartic", 2, output),
        capture_output=True,
        text=True,
        check=False,
    )
    diagnostic = (run.stdout + run.stderr).strip()
    if (
        run.returncode != 1
        or output.exists()
        or not any(code in diagnostic for code in ("K0201", "K0603"))
    ):
        raise RuntimeError(
            f"expected two-probe rejection without publication\n{diagnostic}"
        )
    return {
        "module": "quartic",
        "budget": 2,
        "published": False,
        "diagnostic": diagnostic,
    }


def check_domain(makotoc, package, module):
    source = subprocess.check_output(
        [makotoc, "emit-c", "--library", "--release", package]
    )
    darwin = sys.platform == "darwin"
    # Each fit has a different teacher/preview pair. Use a fresh image path.
    with TemporaryDirectory() as temp:
        library = Path(temp) / (module + (".dylib" if darwin else ".so"))
        subprocess.run(
            [
                "clang",
                "-std=c11",
                "-O3",
                "-fPIC",
                "-dynamiclib" if darwin else "-shared",
                "-x",
                "c",
                "-",
                "-o",
                library,
            ],
            input=source,
            check=True,
        )
        dll = c.CDLL(str(library))
        formula = FORMULAS[module]
        result = {"inputs": DOMAIN}
        for name in ("classify", "preview"):
            function = getattr(dll, f"makoto_6radial_{len(module)}{module}_{name}")
            function.argtypes = [c.c_uint8, c.c_uint8]
            function.restype = c.c_uint8
            exact = 0
            for x in range(256):
                for y in range(256):
                    actual = function(x, y)
                    expected = int(formula(x, y))
                    if actual != expected:
                        raise ValueError(
                            f"{module}::{name}({x}, {y}) gave {actual}, expected {expected}"
                        )
                    exact += 1
            result[f"{name}_exact"] = exact
        return result


def measure(tools, module, output):
    subprocess.run(command(tools.kamotsu, module, tools.probes, output), check=True)
    fit = json.loads((output / "learn.json").read_text())
    model, proof, validation = fit["model"], fit["proof"], fit["validation"]
    probes = validation["probes"]
    measured = validation["inputs"]
    if (
        model["family"] != "radial"
        or proof["obligations"] <= 0
        or proof["assumptions"] != 0
        or not 2 <= measured <= tools.probes
        or probes["budget"] != tools.probes
        or probes["policy"] != "radial-v3"
        or probes["pool_size"] != DOMAIN
        or len(probes["indices"]) != measured
        or len(set(probes["indices"])) != measured
        or not all(0 <= i < DOMAIN for i in probes["indices"])
        or validation["exact"] != measured
        or validation["max_error"] != 0
        or validation["exhaustive"]
    ):
        raise ValueError(f"unexpected fit report for {module}")
    body = Path("src") / f"{module}.mkt"
    source = (output / body).read_text()
    teacher, preview = source.split("pub fn preview(", 1)
    original = (HERE / body).read_text()
    if teacher != original.split("pub fn preview(", 1)[0] or "classify" in preview:
        raise ValueError(f"{module} changed its teacher or still delegates to it")
    return {
        "module": module,
        "budget": tools.probes,
        "labels": measured,
        "unmeasured": DOMAIN - measured,
        "source": source,
        "model": model,
        "validation": validation,
        "proof": proof,
        "full_domain": check_domain(tools.makotoc, output, module),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kamotsu", default="kamotsu")
    parser.add_argument("--makotoc", default="makotoc")
    parser.add_argument("--probes", type=int, default=96, help="cap per fit")
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    fits = []
    with TemporaryDirectory() as temp:
        for module in FORMULAS:
            record = measure(args, module, Path(temp) / module)
            fits.append(record)
            print(
                f"{module} used {record['labels']} labels and matched all {DOMAIN:,} pairs."
            )
        control = reject_underfit(args.kamotsu, Path(temp) / "underfit")
        print("Two probes were insufficient. No package was published.")
    if args.report:
        args.report.write_text(
            json.dumps({"fits": fits, "control": control}, indent=2) + "\n"
        )


if __name__ == "__main__":
    main()
