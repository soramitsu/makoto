"""Summarize the pinned host migration coverage, separating local and linked proofs."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import tomllib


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


def read(path, package, tree=None):
    report = json.loads(path.read_bytes())
    if report["package"] != package:
        raise ValueError(f"Expected coverage for {package} in {path}, found {report['package']}")
    if tree is not None and report["source_tree"] != tree:
        raise ValueError(f"Source tree mismatch in {path}. Expected {tree}, found {report['source_tree']}. "
                         "Rerun proof-coverage for this export.")
    rows = report["obligations"]
    by_id = {r["id"]: r for r in rows}
    if report["profile"] != "makoto-linear/4":
        raise ValueError(f"Expected makoto-linear/4 in {path}, found {report['profile']}")
    if report["definition_admission_error"] or report["unadmitted_definitions"]:
        raise ValueError(f"Unadmitted definitions in {path}")
    if (any(type(report[k]) is not int for k in ("total", "open", "replayed"))
            or not rows or len(by_id) != len(rows) or len(rows) != report["total"]
            or any(type(r["replayed"]) is not bool or r["replayed"] != (r["open_reason"] is None)
                   for r in rows)
            or sum(r["replayed"] for r in rows) != report["replayed"]
            or len(rows) - report["replayed"] != report["open"]):
        raise ValueError(f"Inconsistent coverage counts, IDs or replay outcomes in {path}")
    return by_id


def compare(previous, current):
    shared = previous.keys() & current.keys()
    changed = {key for key in shared if any(previous[key][field] != current[key][field]
                                            for field in ("class", "goal_digest"))}
    retired = previous.keys() - shared
    print(f"{len(shared)} shared IDs, {len(changed)} changed classes or goal digests, "
          f"{len(current) - len(shared)} new IDs, {len(retired)} retired IDs")
    before = {k for k, r in previous.items() if not r["replayed"]}
    after = {k for k, r in current.items() if not r["replayed"]}
    reopened = sorted((shared & after) - before)
    gained = (before & shared) - after
    print(f"{len(gained - changed)} unchanged goals closed, "
          f"{len(gained & changed)} previously open IDs replayed with a changed class or digest, "
          f"{len(before & retired)} retired while open, "
          f"{len(after - shared)} new open IDs, {len(reopened)} reopened")
    if reopened:
        raise ValueError(f"Previously replayed IDs reopened: {reopened}")


def read_export(directory):
    name, modules, tree = inventory(directory)
    trial = tomllib.loads(Path(__file__).with_name("sources.toml").read_text())["services"]
    if name not in trial:
        raise ValueError(f"Expected a host migration, found {name}")
    return name, modules, tree, read(directory / "coverage.json", name, tree)


def shared(reports):
    """Look for recurring proof work, preserving the distinction between IDs and goals."""
    common = set.intersection(*[
        {(key, row["class"]) for key, row in rows.items() if not row["replayed"]}
        for rows in reports.values()
    ])
    identical = sum(len({rows[key]["goal_digest"] for rows in reports.values()}) == 1
                    for key, _ in common)
    groups = Counter(key.split("::")[0] for key, _ in sorted(common))
    print(f"Across {', '.join(reports)} found {len(common)} common open IDs with matching "
          f"classes, {identical} with identical goal digests")
    print("Shared modules", ", ".join(f"{key} ({n})" for key, n in groups.most_common()) or "none")


def module_summary(name, rows):
    selected = [r for key, r in rows.items() if key.startswith(name + "::")]
    if not selected:
        raise ValueError(f"No obligations for module {name}")
    pending = Counter(r["class"] for r in selected if not r["replayed"])
    classes = ", ".join(f"{n} {kind}" for kind, n in sorted(pending.items()))
    print(f"{name} replayed {len(selected) - sum(pending.values())}/{len(selected)}, "
          f"open by class {classes or 'none'}")


def summarize(args):
    name, modules, tree, current = read_export(args.export)
    local = {k for k in current if k.split("::")[0] in modules}
    opened = {k for k, row in current.items() if not row["replayed"]}
    print(f"Source tree {tree}")
    print(f"{name} replayed {len(current) - len(opened)}/{len(current)} including dependencies, "
          f"{len(local - opened)}/{len(local)} in the root modules")
    for label, keys, separator in [("Root items", local & opened, "#"),
                                   ("Linked modules", opened - local, "::")]:
        groups = Counter(key.split(separator)[0] for key in sorted(keys))
        print(label, ", ".join(f"{key} ({n})" for key, n in groups.most_common(8)) or "none")
    for module in args.module:
        module_summary(module, current)
    if args.previous:
        compare(read(args.previous, name), current)
    if args.shared_with:
        reports = {name: current}
        for directory in args.shared_with:
            other, _, _, rows = read_export(directory)
            if other in reports:
                raise ValueError(f"Duplicate package {other}. Use --previous for revision comparisons.")
            reports[other] = rows
        shared(reports)
        opened.update(k for rows in reports.values() for k, row in rows.items() if not row["replayed"])
    if args.require_complete and opened:
        raise ValueError(f"{len(opened)} open obligation IDs")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", type=Path)
    parser.add_argument("--previous", type=Path)
    parser.add_argument("--module", action="append", default=[],
                        help="Show a module's coverage and open classes without narrowing the gate (repeatable)")
    parser.add_argument("--shared-with", type=Path, action="append",
                        help="Show open IDs shared with another trial export (repeatable)")
    parser.add_argument("--require-complete", action="store_true")
    args = parser.parse_args()
    try:
        summarize(args)
    except KeyError as error:
        parser.error(f"Missing manifest or coverage field {error}")
    except (OSError, ValueError, TypeError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
