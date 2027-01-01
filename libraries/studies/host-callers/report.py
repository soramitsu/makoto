"""The packages, sources and proof profile of an exported host trial."""
import hashlib
import json
import tomllib

MODULAR = "makoto-linear/4"
CLOSED_TESTS = "makoto-linear/5"


def root_profile(directory, package):
    manifest = directory / package / "Kamotsu.toml"
    toolchain = tomllib.loads(manifest.read_text()).get("toolchain", {})
    if (not isinstance(toolchain, dict) or toolchain.get("makoto") != "0.2.0"
            or toolchain.get("proof_profile") not in (MODULAR, CLOSED_TESTS)):
        raise ValueError(f"Expected an explicit 0.2.0 trial profile in {manifest}")
    return toolchain["proof_profile"]


def digest(kind, data):
    return "sha256:" + hashlib.sha256(f"makoto.{kind}.v1\0".encode() + data).hexdigest()


def inventory(directory):
    """Rebuild the linked source inventory for these sibling library exports."""
    packages = {f.parent.name: tomllib.loads(f.read_text()) for f in directory.glob("*/Kamotsu.toml")}
    roots = set(packages)
    for name, manifest in packages.items():
        if manifest["package"]["name"] != name:
            raise ValueError(f"Package name mismatch in {name}/Kamotsu.toml")
        for dep, request in manifest.get("dependencies", {}).items():
            if dep not in packages or not isinstance(request, dict) or request.get("path") != f"../{dep}":
                raise ValueError(f"Expected sibling {dep} for {name}")
            roots.discard(dep)
    if len(roots) != 1:
        raise ValueError(f"Expected a single export root, found {sorted(roots)}")
    root = roots.pop()
    # See kamotsu/src/package/local.rs and ofuda/src/inventory.rs. Modules
    # and proof scripts share a namespace. Only metadata uses a prefix.
    records = {}
    for name in packages:
        folder = directory / name
        prefix = "" if name == root else f"dependencies/{name}/"
        for pattern, role in [("Kamotsu.toml", "manifest"), ("Kotowari.toml", "policy"),
                              ("src/*.mkt", "module"), ("proofs/*/*.proof", "script")]:
            for file in folder.glob(pattern):
                path = file.relative_to(folder).as_posix()
                if role in ("manifest", "policy"):
                    path = prefix + path
                if path in records:
                    raise ValueError(f"Duplicate linked file {path}")
                kind = {".spec.mkt": "spec", ".proof.mkt": "proof"}.get("".join(file.suffixes), role)
                records[path] = dict(path=path, role=kind, digest=digest("source", file.read_bytes()))
    data = json.dumps([records[p] for p in sorted(records)], sort_keys=True, separators=(",", ":"))
    return root, set(packages[root]["library"]["modules"]), digest("source-tree", data.encode())


if __name__ == "__main__":
    raise SystemExit("report.py has no command line any more. Run report.sh in the same directory.")
