#!/usr/bin/env python3
"""Compare the C that two versions of the compiler emit for the same programs.

    python3.12 -B formal/search/emitted.py --work DIR --base OTHER_TREE --generated 300

`--base` is a source tree of the other version. Both versions get the programs of `native.py`
and any Core packages. Equal text needs no further comparison of its behavior. A difference is
allowed only in the exported name of a method, `<type>::<method>`, which this version writes
in another way. Every other difference between two texts fails the run.

A program that a version refuses has no text. This version reports a check that lapsed before
its use as the source error E0668. The report counts the programs that the other version refused
with an internal error for the same reason, and names those that it accepted. Any other
difference in what a version accepts fails the run.

With `--controls` the run also changes one character of one emitted text for each mode.
"""
import argparse, collections, concurrent.futures, hashlib, json, os, re, shutil, subprocess, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE))
import native  # noqa: E402

MODES = ("checked", "release", "arm64", "library", "header")
OLD = re.compile(r"makoto_\w+(?:::\w+)+")
CODE = re.compile(r"\b[EU]\d{4}\b")
# The codes of the validator for a place that is used after its check lapsed.
LAPSED = [["E0890", code] for code in ("E0916", "E0920", "E0921")]


def build(work, tree, name):
    package = work / name
    (package / "src").mkdir(parents=True, exist_ok=True)
    shutil.copy2(HERE / "emitted.rs", package / "src/main.rs")
    shutil.copy2(tree / "Cargo.lock", package / "Cargo.lock")
    lines = [f'{c} = {{ path = "{tree / "crates" / c}" }}' for c in native.CRATES] + ['serde_json = "1"']
    (package / "Cargo.toml").write_text(f'[workspace]\n[package]\nname = "emitted_{name}"\nversion = "0.0.0"\nedition = "2021"\n[dependencies]\n' + "\n".join(lines) + "\n")
    subprocess.run(["cargo", "build", "--release", "--offline", "--quiet", "-j", os.environ.get("CARGO_BUILD_JOBS", "4")],
                   cwd=package, env={**os.environ, "CARGO_TARGET_DIR": str(work / f"target-{name}")}, check=True)
    return work / f"target-{name}/release/emitted_{name}"


def named(text):
    """The text of the other version with this version's names, and how many names changed."""
    changed = set()

    def new(match):
        first, *path = match[0].split("::")
        head, kind = first.rsplit("_", 1)
        *types, own = [kind, *path]
        changed.add(match[0])
        return f"{head}_" + "".join(f"{len(t)}{t}" for t in types) + f"_{own}"
    return OLD.sub(new, text), len(changed)


def refusal(old, new):
    """How this version's refusal follows from the rule for lapsed checks, if it does."""
    if new is None or CODE.findall(new) != ["E0668"]:
        return None
    if old is None:
        return "accepted by the other version, refused as a lapsed check"
    return "internal error of the other version, now a lapsed check" if CODE.findall(old) in LAPSED else None


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--work", type=Path, required=True)
    p.add_argument("--base", type=Path, required=True, help="source tree of the other version")
    p.add_argument("--generated", type=int, default=100, help="programs of each of the families `data` and `collections`")
    p.add_argument("--core", type=Path, nargs="*", default=[])
    p.add_argument("--jobs", type=int, default=4)
    p.add_argument("--controls", action="store_true")
    p.add_argument("--report", type=Path)
    a = p.parse_args()
    a.work = a.work.resolve()
    a.work.mkdir(parents=True, exist_ok=True)
    files = native.programs(a.work / "programs", a.generated) + a.core
    lines = {}
    for name, tree in (("before", a.base.resolve()), ("after", ROOT)):
        driver, out = build(a.work, tree, name), a.work / f"c-{name}"
        shutil.rmtree(out, ignore_errors=True)
        out.mkdir()

        def run(k):
            r = subprocess.run([driver, out, *files[k::a.jobs]], capture_output=True, text=True)
            if r.returncode:
                sys.exit(f"{name}: {r.stderr[-800:]}")
            return [json.loads(x) for x in r.stdout.splitlines()]
        with concurrent.futures.ThreadPoolExecutor(a.jobs) as pool:
            lines[name] = {x.pop("program"): x for xs in pool.map(run, range(a.jobs)) for x in xs}
    before, after = lines["before"], lines["after"]
    counts, different, renamed, stricter, seen = collections.Counter(programs=len(files)), {}, {}, [], {}
    for program in sorted(before.keys() | after.keys()):
        x, y = before.get(program, {}), after.get(program, {})
        if "refused" in y or "refused" in x:
            counts["not accepted by the front end"] += 1
            if x != y:
                old, new = x.get("refused"), y.get("refused")
                if why := refusal(old, new):
                    counts[why] += 1
                    stricter += [program] if old is None else []
                else:
                    different[program] = [old or "accepted", new or "accepted"]
            continue
        for mode in MODES:
            if mode not in x and mode not in y:
                continue
            old, new = x.get(mode, ""), y.get(mode, "")
            if old.startswith("refused") or new.startswith("refused"):
                counts[f"{mode}: not emitted"] += 1
                if old != new:
                    different[f"{program} {mode}"] = [old[:200], new[:200]]
                continue
            old, new = Path(old).read_text(), Path(new).read_text()
            text, names = named(old)
            counts[f"{mode}: texts"] += 1
            counts["heap types"] += mode == "checked" and "mk_heap_free(" in new.split("int main(")[0]
            if old == new:
                counts[f"{mode}: equal"] += 1
            elif text == new:
                renamed[f"{program} {mode}"] = names
            else:
                different[f"{program} {mode}"] = ["the texts differ"]
            if mode not in seen and len(new) > 2000:
                seen[mode] = (text, new)
    report = {"schema": "makoto.emitted.v0", "generated": a.generated, "counts": dict(sorted(counts.items())), "renamed": renamed, "stricter": stricter, "different": different,
              "sources": {f: hashlib.sha256((HERE / f).read_bytes()).hexdigest() for f in ("emitted.py", "emitted.rs", "native.py", "data_programs.py", "collection_claims.py")},
              "core": {c.name: hashlib.sha256(c.read_bytes()).hexdigest() for c in a.core}}
    print(json.dumps(report["counts"], indent=1))
    print(f"{len(renamed)} texts differ only in exported method names; {len(different)} differ otherwise")
    print(f"refused only by this version: {' '.join(stricter) or 'none'}")
    for name, why in list(different.items())[:10]:
        print(f"  {name}: {why}")
    failed = bool(different)
    if a.controls:
        report["controls"] = {}
        for mode, (old, new) in seen.items():
            at = next(i for i in range(len(new) // 2, len(new)) if new[i].isdigit())
            changed = new[:at] + str((int(new[at]) + 1) % 10) + new[at + 1:]
            report["controls"][mode] = found = named(old)[0] != changed and old != changed
            print(f"changed digit in {mode}: {'found' if found else 'NOT found'}")
            failed |= not found
        failed |= set(seen) != set(MODES)
        # Refusals that the rule for lapsed checks does not explain.
        other = {"accepted now": ('"E0890" (E0916)', None), "another new code": (None, '"E0308"'),
                 "another old code": ('"E0308"', '"E0668"'), "two new codes": (None, '"E0668" "E0308"')}
        for name, (old, new) in other.items():
            report["controls"][name] = found = refusal(old, new) is None
            print(f"refusal, {name}: {'found' if found else 'NOT found'}")
            failed |= not found
    if a.report:
        a.report.write_text(json.dumps(report, indent=1, sort_keys=True) + "\n")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
