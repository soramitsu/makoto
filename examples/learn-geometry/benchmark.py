"""Learn geometric classifiers and exhaustively check their native outputs."""

import argparse
import ctypes as c
import json
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
DOMAIN = 256 * 256
FORMULAS = {
    "diagonal": lambda a, b: a + b > 237,
    "stripe": lambda a, b: abs(a - b) > 39,
    "tilt": lambda a, b: 2 * a - b > 107,
    "slope": lambda a, b: 5 * a - 3 * b > 173,
    "band": lambda a, b: abs(5 * a - 3 * b) > 70,
}


def command(kamotsu, module, probes, output):
    # Always start from the original package. No earlier preview is reused.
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
        "geometry",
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
        command(kamotsu, "diagonal", 2, output),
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
        "module": "diagonal",
        "budget": 2,
        "published": False,
        "diagnostic": diagnostic,
    }


def check_domain(makotoc, package, module):
    source = subprocess.check_output(
        [makotoc, "emit-c", "--library", "--release", package]
    )
    darwin = sys.platform == "darwin"
    # Use a distinct library name per fit to prevent reusing a prior native image.
    library = package.with_suffix(".dylib" if darwin else ".so")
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
        function = getattr(dll, f"makoto_8geometry_{len(module)}{module}_{name}")
        function.argtypes = [c.c_uint8, c.c_uint8]
        function.restype = c.c_uint8
        exact = 0
        for a in range(256):
            for b in range(256):
                actual = function(a, b)
                expected = int(formula(a, b))
                if actual != expected:
                    raise ValueError(
                        f"{module}::{name}({a}, {b}) gave {actual}, expected {expected}"
                    )
                exact += 1
        result[f"{name}_exact"] = exact
    return result


def measure(tools, module, output):
    subprocess.run(command(tools.kamotsu, module, tools.probes, output), check=True)
    fit = json.loads((output / "learn.json").read_text())
    model, proof, validation = fit["model"], fit["proof"], fit["validation"]
    measured = validation["inputs"]
    if (
        model["family"] != "geometry"
        or proof["obligations"] <= 0
        or proof["assumptions"] != 0
        or not 2 <= measured <= tools.probes
        or validation["probes"]["budget"] != tools.probes
        or validation["probes"]["policy"] != "projected-cuts-v1"
        or len(set(validation["probes"]["indices"])) != measured
        or validation["exact"] != measured
        or validation["max_error"] != 0
        or validation["exhaustive"]
    ):
        raise ValueError(f"unexpected fit report for {module}")
    body = Path("src") / f"{module}.mkt"
    source = (output / body).read_text()
    preview = source.split("pub fn preview(", 1)[1]
    if source == (HERE / body).read_text() or "classify" in preview:
        raise ValueError(f"{module}::preview still delegates to its teacher")
    return {
        "module": module,
        "budget": tools.probes,
        "labels": measured,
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
    parser.add_argument("--probes", type=int, default=24, help="cap per fit")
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
