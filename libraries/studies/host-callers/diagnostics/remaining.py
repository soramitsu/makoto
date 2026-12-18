"""Validate check.py --open-goals output and group remaining obligations by source file."""

import argparse
from collections import Counter, defaultdict
import csv
from html import escape
import os
from pathlib import Path
import re
import sys
from urllib.parse import quote

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from report import CLOSED_TESTS, MODULAR, read_export

COLUMNS = ["trial", "scope", "kind", "location", "class", "id", "goal_digest", "open_reason"]
KINDS = {"test", "function", "refinement", "spec", "lemma", "axiom", "example"}


def sources(export):
    """Only exact paths from the linked packages can be source locations."""
    paths = {}
    for manifest in export.glob("*/Kamotsu.toml"):
        for path in manifest.parent.glob("src/*.mkt"):
            key = path.relative_to(manifest.parent).as_posix()
            if key in paths or path.resolve() != path:
                raise ValueError(f"Ambiguous or indirect source path {path}")
            paths[key] = path
    return paths


def locate(location, paths, lines):
    if location == "generated":
        return None, 0
    match = re.fullmatch(r"(src/[^/]+\.mkt):([1-9][0-9]*):([1-9][0-9]*)", location)
    if not match or match[1] not in paths:
        raise ValueError(f"Invalid source location {location!r}")
    path = paths[match[1]]
    if path not in lines:
        lines[path] = path.read_text(encoding="utf-8").splitlines()
    line, column = int(match[2]), int(match[3])
    if line > len(lines[path]) or column > len(lines[path][line - 1]) + 1:
        raise ValueError(f"Out-of-range source location {location} in {path}")
    return path, line


def read_goals(exports, opened, *, profile=MODULAR):
    """Consume exactly the open coverage rows in the order of the supplied exports."""
    trials = {}
    with opened.open(encoding="utf-8", newline="") as stream:
        records = csv.DictReader(stream, delimiter="\t", strict=True)
        if records.fieldnames != COLUMNS:
            raise ValueError("Expected the TSV header written by check.py --open-goals")
        for directory in exports:
            export = directory.resolve()
            paths = sources(export)
            name, modules, _, rows = read_export(export, profile=profile)
            if name in trials:
                raise ValueError(f"Duplicate trial {name}")
            trials[name] = []
            lines = {}
            for key, row in rows.items():
                if row["replayed"]:
                    continue
                record = next(records, None)
                if record is None:
                    raise ValueError(f"Missing open goal {name} {key}")
                scope = "root" if key.partition("::")[0] in modules else "dependency"
                if (None in record or record["trial"] != name or record["scope"] != scope
                        or record["kind"] not in KINDS
                        or any(record[k] != row[k] for k in ("id", "class", "goal_digest", "open_reason"))):
                    raise ValueError(f"Wrong open goal at TSV line {records.line_num}, expected {name} {key}")
                # A call's precondition can point into the callee's spec file.
                path, line = locate(record["location"], paths, lines)
                trials[name].append(dict(record, path=path, line=line))
        if next(records, None) is not None:
            raise ValueError(f"Extra open goal at TSV line {records.line_num}")
    return trials


def file_table(rows, output):
    if not rows:
        yield "None."
        return
    groups = defaultdict(list)
    for row in rows:
        groups[row["path"]].append(row)
    yield "| Source | Open | Items | Classes | First affected item |"
    yield "| --- | ---: | ---: | --- | --- |"
    for path, group in sorted(groups.items(), key=lambda pair: -len(pair[1])):
        first = min(group, key=lambda r: r["line"])
        items = {r["id"].partition("#")[0] for r in group}
        counts = Counter(r["class"] for r in group)
        classes = ", ".join(f"{n} {kind}" for kind, n in counts.most_common())
        link = "generated"
        if path is not None:
            label = path.relative_to(path.parents[2]).as_posix()
            relative = Path(os.path.relpath(path, output.parent)).as_posix()
            link = f"[{label}]({quote(relative)}#L{first['line']})"
        yield f"| {link} | {len(group)} | {len(items)} | {classes} | {first['id'].partition('#')[0]} |"


def overlap_table(trials):
    """Partition IDs by the exact set of programs where they are open."""
    if len(trials) < 2:
        return
    occurrences = defaultdict(dict)
    for program, rows in trials.items():
        for row in rows:
            occurrences[row["id"]][program] = row
    if not occurrences:
        return
    counts = Counter()
    changed = Counter()
    reasons = Counter()
    for programs in occurrences.values():
        names = tuple(programs)
        counts[names] += 1
        changed[names] += len({(r["class"], r["goal_digest"]) for r in programs.values()}) > 1
        reasons[names] += len({r["open_reason"] for r in programs.values()}) > 1
    yield "\n## Open IDs across programs\n"
    total = sum(map(len, trials.values()))
    yield (f"The {total} open entries contain **{len(occurrences)} distinct IDs**. "
           "Each ID counts once in the row for exactly the programs where it remains open. "
           "A shared ID can refer to different goals in each program.\n")
    yield "| Open in | Distinct IDs | Different classes or digests | Different reasons |"
    yield "| --- | ---: | ---: | ---: |"
    for names in sorted(counts, key=lambda names: (-len(names), -counts[names], names)):
        yield f"| {', '.join(names)} | {counts[names]} | {changed[names]} | {reasons[names]} |"


def class_table(trials):
    """Count each ID once, keeping all its classes if programs disagree."""
    by_id = defaultdict(set)
    for rows in trials.values():
        for row in rows:
            by_id[row["id"]].add(row["class"])
    if not by_id:
        return
    totals = Counter(tuple(sorted(classes)) for classes in by_id.values())
    yield "\n## Kinds of proof obligations\n"
    yield "| Classes recorded for an ID | Distinct open IDs |"
    yield "| --- | ---: |"
    for classes, count in sorted(totals.items(), key=lambda item: (-item[1], item[0])):
        label = ", ".join(escape(" ".join(c.splitlines())).replace("|", "&#124;") for c in classes)
        yield f"| {label} | {count} |"


def reason_table(trials):
    """Count one recorded reason per obligation in each linked program."""
    counts = [Counter(row["open_reason"] for row in rows) for rows in trials.values()]
    totals = Counter()
    for column in counts:
        totals.update(column)
    if not totals:
        return
    yield "\n## Why proofs remain open\n"
    yield "| Recorded reason | " + " | ".join(trials) + " |"
    yield "| --- |" + " ---: |" * len(trials)
    for reason in sorted(totals, key=lambda r: (-totals[r], r)):
        label = escape(" ".join(reason.splitlines())).replace("|", "&#124;")
        yield f"| {label} | " + " | ".join(str(column[reason]) for column in counts) + " |"


def markdown(trials, output, *, profile=MODULAR):
    yield "# Remaining source obligations\n"
    yield f"Proof profile `{profile}`\n"
    yield ("Each count includes the listed program's linked dependencies. Shared source files can generate "
           "different goals in different programs. The item kind comes from Ukehi and the compiler's test flag. "
           "All of these obligations still count toward release.\n")
    yield "| Program | Open goals | Goals in tests | Tests affected | Goals outside tests | Of those, in root |"
    yield "| --- | ---: | ---: | ---: | ---: | ---: |"
    for name, rows in trials.items():
        other = [r for r in rows if r["kind"] != "test"]
        root = sum(r["scope"] == "root" for r in other)
        tests = {r["id"].partition("#")[0] for r in rows if r["kind"] == "test"}
        yield f"| {name} | {len(rows)} | {len(rows) - len(other)} | {len(tests)} | {len(other)} | {root} |"
    yield from class_table(trials)
    yield from overlap_table(trials)
    yield from reason_table(trials)
    for name, rows in trials.items():
        yield f"\n## {name}\n"
        for test, title in ((False, "Other items"), (True, "Test bodies")):
            yield f"### {title}\n"
            yield from file_table([r for r in rows if (r["kind"] == "test") == test], output)
            yield ""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--open-goals", required=True, type=Path, metavar="FILE", help="check.py TSV")
    parser.add_argument("--output", required=True, type=Path, metavar="FILE", help="Markdown destination")
    parser.add_argument("--closed-tests", action="store_true",
                        help=f"require {CLOSED_TESTS} on all trial exports (default {MODULAR})")
    parser.add_argument("exports", nargs="+", type=Path, help="trial exports in TSV order")
    args = parser.parse_args()
    try:
        profile = CLOSED_TESTS if args.closed_tests else MODULAR
        trials = read_goals(args.exports, args.open_goals, profile=profile)
        output = args.output.resolve()
        output.write_text("\n".join(markdown(trials, output, profile=profile)) + "\n", encoding="utf-8")
    except (csv.Error, KeyError, OSError, TypeError, ValueError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
