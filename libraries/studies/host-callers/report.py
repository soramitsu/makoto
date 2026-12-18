"""Summarize the pinned host migration coverage, separating local and linked proofs."""
import argparse
from collections import Counter
import csv
import hashlib
import json
from pathlib import Path
import re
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


def check_test_details(row, profile, path):
    """A closed reduction proves the profiled test claim. Preserve its separate modular identity."""
    modular = row.get("modular_goal_digest")
    if modular is not None:
        if (profile != CLOSED_TESTS or row["class"] != "assert" or modular == row["goal_digest"]
                or not all(isinstance(d, str) and re.fullmatch(r"sha256:[0-9a-f]{64}", d)
                           for d in (modular, row["goal_digest"]))):
            raise ValueError(f"Invalid modular goal digest for {row['id']} in {path}")
    reduction = row.get("test_reduction")
    if row["translation"] == "closed_test":
        if (modular is None or row["evidence_profile"] != CLOSED_TESTS
                or not isinstance(reduction, dict) or reduction.keys() != {"steps", "visits"}
                or any(type(n) is not int or not 0 <= n < 2**64 for n in reduction.values())
                or not reduction["visits"] < reduction["steps"] <= 100_000_000):
            raise ValueError(f"Inconsistent closed test reduction for {row['id']} in {path}")
    elif reduction is not None:
        raise ValueError(f"Unexpected test reduction for {row['id']} in {path}")


def check_replay_details(report, path):
    """Reconcile current proof-coverage rows with both compiler histograms."""
    translations, reasons = Counter(), Counter()
    for row in report["obligations"]:
        translation, profile = row["translation"], row["evidence_profile"]
        check_test_details(row, report["profile"], path)
        if row["replayed"]:
            # A rule may have its own evidence profile under the package profile.
            if not all(isinstance(value, str) and value.strip() for value in (translation, profile)):
                raise ValueError(f"Missing replay details for {row['id']} in {path}")
            # /5 extends the package with a new top-level receipt. Direct
            # proofs keep the /4 wire format, including prepared variants.
            if (profile == CLOSED_TESTS) != (translation == "closed_test"):
                raise ValueError(f"Wrong evidence profile for {row['id']} in {path}")
            translations[translation] += 1
        else:
            reason = row["open_reason"]
            if (translation is not None or profile is not None
                    or not isinstance(reason, str) or not reason.strip()):
                raise ValueError(f"Inconsistent open obligation {row['id']} in {path}")
            reasons[reason] += 1
    for field, expected in (("translation_counts", translations), ("open_reasons", reasons)):
        counts = report.get(field)
        if counts != dict(expected) or any(type(n) is not int for n in counts.values()):
            raise ValueError(f"Inconsistent {field} in {path}")


def read(path, package, tree=None, *, profile=None):
    report = json.loads(path.read_bytes())
    if report["package"] != package:
        raise ValueError(f"Expected coverage for {package} in {path}, found {report['package']}")
    if tree is not None and report["source_tree"] != tree:
        raise ValueError(f"Source tree mismatch in {path}. Expected {tree}, found {report['source_tree']}. "
                         "Rerun proof-coverage for this export.")
    rows = report["obligations"]
    by_id = {r["id"]: r for r in rows}
    if report["profile"] not in (MODULAR, CLOSED_TESTS) or (profile and report["profile"] != profile):
        expected = profile or f"{MODULAR} or {CLOSED_TESTS}"
        raise ValueError(f"Expected {expected} in {path}, found {report['profile']}")
    if report["definition_admission_error"] or report["unadmitted_definitions"]:
        raise ValueError(f"Unadmitted definitions in {path}")
    if (any(type(report[k]) is not int for k in ("total", "open", "replayed"))
            or not rows or len(by_id) != len(rows) or len(rows) != report["total"]
            or any(type(r["replayed"]) is not bool or r["replayed"] != (r["open_reason"] is None)
                   for r in rows)
            or sum(r["replayed"] for r in rows) != report["replayed"]
            or len(rows) - report["replayed"] != report["open"]):
        raise ValueError(f"Inconsistent coverage counts, IDs or replay outcomes in {path}")
    # Previous ID inventories can predate the detailed replay fields.
    if (tree is not None or report["profile"] == CLOSED_TESTS
            or "translation_counts" in report or "open_reasons" in report):
        check_replay_details(report, path)
    return by_id


def write_open_changes(path, previous, current, keys):
    """Describe entries and exits from the open set without counting retirement as replay."""
    def describe(rows, key):
        if key not in rows:
            return "absent", "", ""
        row = rows[key]
        return ("replayed" if row["replayed"] else "open"), row["class"], row["goal_digest"]

    with path.open("x", encoding="utf-8", newline="") as output:
        writer = csv.writer(output, delimiter="\t", lineterminator="\n")
        writer.writerow(["id", "previous", "previous_class", "previous_digest",
                         "current", "current_class", "current_digest"])
        for key in sorted(keys):
            writer.writerow([key, *describe(previous, key), *describe(current, key)])


def compare(previous, current, *, open_changes=None):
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
    if open_changes is not None:
        write_open_changes(open_changes, previous, current, before ^ after)
    if reopened:
        raise ValueError(f"Previously replayed IDs reopened: {reopened}")


def read_export(directory, *, profile=MODULAR):
    name, modules, tree = inventory(directory)
    trial = tomllib.loads(Path(__file__).with_name("sources.toml").read_text())["services"]
    if name not in trial:
        raise ValueError(f"Expected a host migration, found {name}")
    selected = root_profile(directory, name)
    if selected != profile:
        raise ValueError(f"Expected {profile} in {name}/Kamotsu.toml, found {selected}")
    return name, modules, tree, read(directory / "coverage.json", name, tree, profile=selected)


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
    profile = CLOSED_TESTS if getattr(args, "closed_tests", False) else MODULAR
    name, modules, tree, current = read_export(args.export, profile=profile)
    local = {k for k in current if k.split("::")[0] in modules}
    opened = {k for k, row in current.items() if not row["replayed"]}
    print(f"Source tree {tree}")
    print(f"Proof profile {profile}")
    if profile == CLOSED_TESTS:
        eligible = sum(r.get("modular_goal_digest") is not None for r in current.values())
        visits = [r["test_reduction"]["visits"] for r in current.values() if r["translation"] == "closed_test"]
        print(f"{eligible} profiled test assertions, {len(visits)} replayed by closed test reduction "
              f"({visits.count(0)} with zero visits)")
    print(f"{name} replayed {len(current) - len(opened)}/{len(current)} including dependencies, "
          f"{len(local - opened)}/{len(local)} in the root modules")
    for label, keys, separator in [("Root items", local & opened, "#"),
                                   ("Linked modules", opened - local, "::")]:
        groups = Counter(key.split(separator)[0] for key in sorted(keys))
        print(label, ", ".join(f"{key} ({n})" for key, n in groups.most_common(8)) or "none")
    for module in args.module:
        module_summary(module, current)
    if args.previous:
        compare(read(args.previous, name), current, open_changes=getattr(args, "open_changes", None))
    if args.shared_with:
        reports = {name: current}
        for directory in args.shared_with:
            other, _, _, rows = read_export(directory, profile=profile)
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
    parser.add_argument("--closed-tests", action="store_true",
                        help=f"require {CLOSED_TESTS} on current exports (default {MODULAR})")
    parser.add_argument("--previous", type=Path)
    parser.add_argument("--open-changes", type=Path, metavar="FILE",
                        help="write a new TSV of IDs entering or leaving the open set since --previous")
    parser.add_argument("--module", action="append", default=[],
                        help="Show a module's coverage and open classes without narrowing the gate (repeatable)")
    parser.add_argument("--shared-with", type=Path, action="append",
                        help="Show open IDs shared with another trial export (repeatable)")
    parser.add_argument("--require-complete", action="store_true")
    args = parser.parse_args()
    if args.open_changes and not args.previous:
        parser.error("--open-changes requires --previous")
    try:
        summarize(args)
    except KeyError as error:
        parser.error(f"Missing manifest or coverage field {error}")
    except (OSError, ValueError, TypeError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
