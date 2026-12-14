"""Prove all original std/text obligations with Lean."""
import argparse
import hashlib
from pathlib import Path
import subprocess
import tempfile

from kvstore_decrease import DEFS as STORE_DEFS
from linked_goals import family_proofs, lean_environment, observer, prove_module, read_inventory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
# Reviewed declarations and rules-2 goal identities from the unlinked text package.
DEFS = "6a8a6472b4aced5b337fd9d1390c259a4212e0111d8f05bb20c7b87153346294"
# Ordered IDs, classes and goal digests, including every source example.
INVENTORY = "9ba7964aba91638a2c1455e3751852c78bda7f5065088082742d761a013b2b1a"


def observe(exe, directory, package, sources):
    directory.mkdir()
    files = [f for source in sources for f in sorted((ROOT / source / "src").glob("*.mkt"))]
    subprocess.run([exe, directory, package, *files], check=True)
    return string_goals(directory, package)


def string_goals(directory, package):
    if package == "makoto_text":
        check_inventory(directory)
        return read_inventory(directory, package, DEFS)
    if package != "kvstore":
        raise ValueError(f"unexpected package {package}")
    declarations, linked = read_inventory(directory, package, STORE_DEFS)
    return declarations, {k: v for k, v in linked.items() if k.startswith("string::")}


def check_inventory(directory):
    if hashlib.sha256((directory / "inventory.tsv").read_bytes()).hexdigest() != INVENTORY:
        raise ValueError("review the changed text inventory")


def proofs(goals, templates=HERE):
    parts = ("Contracts", "Definitions", "Methods", "Widths", "Transfer", "Examples")
    return family_proofs(goals, templates, "Text", parts)


def prove(directory, module, declarations, statements, env):
    prove_module(directory, module, declarations, proofs(statements), env)
    print(f"{module} checked {len(statements)} string obligations, plus boundary cases.", flush=True)


def check(exe, work, linked):
    env = lean_environment(work)
    defs, statements = observe(exe, work / "text", "makoto_text", ["std/text"])
    prove(work, "Text", defs, statements, env)
    if linked:
        # The linked Defs digest and goal identities differ. Compare raw statements
        # and check the proofs again under all declarations of the actual package.
        defs, actual = observe(exe, work / "store", "kvstore",
                               ["std/text", "std/collections", "examples/0.2/kvstore"])
        if statements != actual:
            raise ValueError("the linked string IDs, classes or statements differ from the originals")
        prove(work, "StoreText", defs, actual, env)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kvstore", action="store_true", help="also check the linked store declarations")
    parser.add_argument("--release", action="store_true", help="use release-mode Rust libraries")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="makoto-text-") as tmp:
        work = Path(tmp)
        check(observer(work, HERE / "text_contracts.rs", args.release), work, args.kvstore)


if __name__ == "__main__":
    main()
