"""Export a pinned host migration for proof work in a new directory."""
import argparse
from pathlib import Path
import sys
import tomllib
import tempfile

if __package__:
    from . import contracts
    from .report import CLOSED_TESTS, MODULAR, inventory, root_profile
else:
    import contracts
    from report import CLOSED_TESTS, MODULAR, inventory, root_profile

HERE = Path(__file__).resolve().parent
LIBRARIES = HERE.parents[1]
sys.path.insert(0, str(LIBRARIES))
import checkout


def select_closed_tests(directory, package):
    """Change only the root profile after the pinned exports have been checked."""
    manifest = directory / package / "Kamotsu.toml"
    before = manifest.read_bytes()
    old = f'proof_profile = "{MODULAR}"'.encode()
    new = f'proof_profile = "{CLOSED_TESTS}"'.encode()
    if root_profile(directory, package) != MODULAR or before.count(old) != 1:
        raise ValueError(f"Expected the original {MODULAR} trial manifest in {manifest}")
    after = before.replace(old, new)
    expected = tomllib.loads(before.decode())
    expected["toolchain"]["proof_profile"] = CLOSED_TESTS
    if tomllib.loads(after.decode()) != expected:
        raise ValueError(f"Could not select {CLOSED_TESTS} in {manifest}")
    manifest.write_bytes(after)


def main():
    pins = checkout.load_export_sources(LIBRARIES)
    parser = argparse.ArgumentParser(description=__doc__)
    roots = tomllib.loads((HERE / "sources.toml").read_text())["services"]
    parser.add_argument("package", choices=sorted(roots))
    parser.add_argument("destination", type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--original", action="store_true", help="reproduce the earlier modular baseline")
    mode.add_argument("--vectors", type=Path, metavar="EQUATIONS",
                      help="attach the finite vectors written by contracts/equations.sh")
    mode.add_argument("--modular-contracts", action="store_true", help="strengthen the /4 contracts (default)")
    mode.add_argument("--closed-tests", action="store_true",
                        help=f"select {CLOSED_TESTS} for the trial root only (default {MODULAR})")
    args = parser.parse_args()
    released = checkout.release_patches(LIBRARIES, pins, services=True)
    if args.destination.exists() or args.destination.is_symlink():
        raise ValueError(f"destination already exists at {args.destination}")
    with tempfile.TemporaryDirectory(dir=args.destination.parent) as tmp:
        stage = Path(tmp).resolve() / "export"
        if args.original or args.closed_tests or args.vectors:
            patches = checkout.host_patches(LIBRARIES, pins, released)
            names = checkout.export_release(LIBRARIES, pins, patches, args.package, stage, services=True)
            if inventory(stage)[2] != contracts.inventory()[args.package]["original"]:
                raise ValueError(f"Unexpected original tree for {args.package}")
            if args.vectors:
                contracts.apply_patches(stage, contracts.HERE)
                if inventory(stage)[2] != contracts.inventory()[args.package]["general"]:
                    raise ValueError(f"Unexpected general contract tree for {args.package}")
            contracts.apply_patches(stage, contracts.HERE / "scratch")
            if args.vectors:
                expected = contracts.inventory()[args.package]
                if contracts.attach(stage, contracts.equations(args.vectors)) != (expected["functions"], expected["vectors"]):
                    raise ValueError(f"Unexpected vector count for {args.package}")
            if args.closed_tests:
                select_closed_tests(stage, args.package)
        else:
            names = checkout.export_catalog(LIBRARIES, pins, released, args.package, stage, services=True)
        stage.rename(args.destination)
    name, _, tree = inventory(args.destination)
    if name != args.package:
        raise ValueError(f"Expected {args.package} as the root of the export, found {name}")
    print(f"Exported {len(names)} packages for the {name} study.")
    print(f"Proof profile {root_profile(args.destination, name)}")
    print(f"Source tree {tree}")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError) as error:
        sys.exit(f"Could not export host migration. {error}")
