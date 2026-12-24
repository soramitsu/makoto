"""Qualify the version dispatch and compact record modules in an isolated 0.2 library."""
import argparse
from pathlib import Path
import shutil
import sys
import tempfile

from report import inventory

HERE = Path(__file__).resolve().parent
WORKSPACE = HERE.parents[2]
sys.path.insert(0, str(WORKSPACE))
from fields.evidence import reject_zero_weights
from libraries import checkout
from libraries.studies.qualification import isolated_env, qualify_export, require

DEPENDENCIES = ("norito", "sha2", "simdutf8")
MODULES = {"iroha_version": "version_wire", "iroha_data_model": "compact_record"}
TREE = "sha256:7b6d824fe58339c36d572a3edba92b7af19200a641e87689d04d3c27cc887c89"
MANIFEST = '''[package]
name = "record_reader"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"

[library]
modules = ["version_wire", "compact_record"]

[dependencies]
norito = { path = "../norito" }
'''


def pinned_sources(destination):
    """Export just the reader inputs. The final tree check covers the same sources in either mode."""
    libraries = WORKSPACE / "libraries"
    pins = checkout.load_export_sources(libraries)
    catalog = checkout.release_patches(libraries, pins, services=True)
    trials = checkout.release_patches(HERE, pins, services=True)
    require(not catalog.keys() & trials.keys(), "Trial replaces an existing catalog patch")
    names = checkout.export_release(libraries, pins, catalog | trials, "norito", destination)
    require(names == sorted(DEPENDENCIES), "Review the reader dependencies")
    for name in MODULES:
        checkout.export_package(libraries, destination, name, pins[name], trials[name])
    return destination


def prepare(export, work):
    if export is None:
        export = pinned_sources(work / "pinned")
    else:
        name, _, _ = inventory(export)
        require(name in ("iroha", "iroha_p2p"), "Expected a complete client or peer trial export")
    for dep in DEPENDENCIES:
        shutil.copytree(export / dep, work / dep, ignore=shutil.ignore_patterns("target", "Kamotsu.lock"))
    package = work / "record_reader"
    (package / "src").mkdir(parents=True)
    (package / "Kamotsu.toml").write_text(MANIFEST)
    for lib, module in MODULES.items():
        for path in (export / lib / "src").glob(module + ".*mkt"):
            shutil.copy2(path, package / "src")
    require(inventory(work)[2] == TREE, "Review the linked record reader source inventory")
    return package


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", type=Path, nargs="?",
                        help="use a complete client or peer export instead of five pinned Git checkouts")
    parser.add_argument("--kamotsu", type=Path, default=WORKSPACE / "target/release/kamotsu")
    parser.add_argument("--sanitize", action="store_true")
    parser.add_argument("--controls", action="store_true", help="also reject changed witness weights")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="makoto-records-") as tmp:
        work = Path(tmp).resolve()
        tool = work / "kamotsu"
        shutil.copy2(args.kamotsu, tool)
        tool.chmod(0o555)
        package = prepare(args.export, work)
        env = isolated_env(work)
        qualify_export(tool, package, env, goals=2980, cases=234,
                       profile="makoto-linear/4", capabilities=[], native=True, sanitize=args.sanitize)
        if args.controls:
            reject_zero_weights(tool, package, env)


if __name__ == "__main__":
    main()
