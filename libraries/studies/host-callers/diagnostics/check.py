"""Build and run the comparison drivers of the Python programs beside this file."""
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
WORKSPACE = HERE.parents[3]
sys.path[:0] = [str(WORKSPACE), str(HERE.parent)]
from libraries.studies.qualification import isolated_env


def compile_driver(work, name, package, tree):
    """Build NAME.mkt with the modules of one exported tree, and their original tests beside it."""
    # The work directory can already contain a package named after the driver.
    (work / "drivers").mkdir(exist_ok=True)
    binary = work / "drivers" / name
    subprocess.run(["sh", HERE / "driver.sh", package, tree, binary, name], check=True)
    return binary


def run_driver(driver, name, tree, data, work):
    """Run the original tests, then require a false contract to stop the driver before using its answers."""
    env = isolated_env(work)
    # The transport tests need no peer. Deny any connection where the system can.
    guard = []
    if shutil.which("sandbox-exec"):
        guard = ["sandbox-exec", "-p", "(version 1) (allow default) (deny network*)"]
    subprocess.run([*guard, driver.with_name(driver.name + "-tests")], cwd=work, env=env,
                   stdin=subprocess.DEVNULL, check=True)
    control = subprocess.run([driver, "--contract-control"], cwd=work, env=env,
                             stdin=subprocess.DEVNULL, capture_output=True)
    if control.returncode == 0 or control.stdout + control.stderr != b"Makoto runtime check failed\n":
        raise ValueError("The driver does not enforce runtime contracts")
    # Some contracts recurse once for each byte of a frame.
    return subprocess.check_output(["sh", "-c", 'ulimit -s "$(ulimit -H -s)"; exec "$@"', "driver", driver, tree, name],
                                   cwd=work, input=data, env=env).decode()


def check_comparisons(output, expected, *, cases=None):
    """An empty or outdated prebuilt driver can exit successfully without running the cases."""
    summary, _, output = output.partition("\n")
    linked = re.fullmatch(r"([0-9]+) tests, ([0-9]+) examples", summary)
    if not linked or (cases is not None and tuple(map(int, linked.groups())) != cases):
        raise ValueError(f"Unexpected test and example counts: {summary!r}")
    matched = {}
    for line in output.splitlines():
        result = re.fullmatch(r"(.+) matched ([1-9][0-9]*) (?:cases?|calls?)", line)
        if not result:
            raise ValueError(f"Invalid comparison result {line}")
        operation, count = result.groups()
        if operation in matched:
            raise ValueError(f"Duplicate comparison result for {operation}")
        matched[operation] = int(count)
    if matched != expected:
        raise ValueError(f"Unexpected driver comparisons {matched}, expected {expected}")


def run_comparisons(kind, binary, package, tree, data, expected, *, cases=None):
    with tempfile.TemporaryDirectory(prefix=f"{kind}-") as tmp:
        work = Path(tmp).resolve()
        driver = binary.resolve() if binary else compile_driver(work, kind, package, tree)
        output = run_driver(driver, kind, tree, data, work)
        check_comparisons(output, expected, cases=cases)
        print(output, end="")


if __name__ == "__main__":
    raise SystemExit("check.py has no command line any more. Run check.sh in the same directory.")
