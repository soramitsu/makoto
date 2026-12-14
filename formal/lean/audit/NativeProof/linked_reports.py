"""Bind complete rules-2 coverage reports to the observed sources and producer.

These checks validate the producer's report. Release verification must still
regenerate the package and replay the evidence with the matching verifier.
"""
from collections import Counter
from pathlib import Path
import re
import subprocess

import evidence_wire
from receipt_identity import PRELUDE, PREPARED_PROFILES, PROFILE_4, canonical, tagged

ROOT = Path(__file__).resolve().parents[4]
SOURCES = {
    "makoto_text": ("std/text",),
    "makoto_collections": ("std/text", "std/collections"),
    "kvstore": ("std/text", "std/collections", "examples/0.2/kvstore"),
}
ROW_KEYS = {"id", "class", "goal_digest", "replayed", "open_reason", "translation", "evidence_profile"}
# Coverage reruns search. Pin its ordered rule choices independently of
# build identity. A histogram alone cannot detect swaps between goals.
REPLAY_RULES = {
    "makoto_text": "sha256:4a946bc25d38c33eea6f8e30c77a40a52f81acdbef9e5bbe641b244c09deee94",
    "makoto_collections": "sha256:619481fa673495bdf054811dd9fe04feccb111059c0ae73a7bfc0b20dc132ad0",
    "kvstore": "sha256:ce7e51c8b3d040115133ff737051aedee066a18c99becb80abe61f189e7fc95a",
}


def source_tree(package):
    """Rebuild the flat source records of these three closures, excluding the synthetic entry."""
    *libraries, source = SOURCES[package]
    files = {}

    def record(name, role, data):
        if name in files:
            raise ValueError(f"duplicate linked source {name}")
        files[name] = dict(path=name, role=role, digest=tagged("source", data))

    record("Kamotsu.toml", "manifest", (ROOT / source / "Kamotsu.toml").read_bytes())
    policy = ROOT / source / "Kotowari.toml"
    if policy.exists():
        record("Kotowari.toml", "policy", policy.read_bytes())
    if libraries:
        # The compiler generates one manifest for the imported std modules
        # (compiler::std_manifest), rather than linking the package manifests.
        modules = sorted(p.stem for lib in libraries for p in (ROOT / lib / "src").glob("*.mkt")
                         if not p.stem.endswith((".proof", ".spec")))
        manifest = (
            '[package]\nname = "std"\nversion = "0.2.0"\nedition = "2027"\n\n'
            '[toolchain]\nmakoto = "0.2.0"\nproof_profile = "makoto-linear/4"\n\n'
            '[dependencies]\n\n[library]\nmodules = [' + ", ".join(f'"{m}"' for m in modules) + ']\n\n'
            '[verification]\nmemory_safety = "required"\narithmetic_safety = "required"\n'
            'functional_correctness = "required"\nconcurrency_safety = "required"\n\n'
            '[capabilities]\n' + "".join(f"{cap} = true\n" for cap in "alloc env fs io net rand thread time".split())
        )
        record("dependencies/std/Kamotsu.toml", "manifest", manifest.encode())
    for directory in SOURCES[package]:
        for p in (ROOT / directory / "src").glob("*.mkt"):
            role = "proof" if p.stem.endswith(".proof") else "spec" if p.stem.endswith(".spec") else "module"
            record(f"src/{p.name}", role, p.read_bytes())
    return tagged("source-tree", canonical([files[k] for k in sorted(files)]))


def replay_base(kamotsu, definitions, inventory):
    # proof-coverage omits the build fingerprint, which varies across hosts.
    # Use the exact compiler that produced the reports, outside of the JSON.
    version = subprocess.check_output([kamotsu.resolve(strict=True), "--version"], text=True)
    build = re.fullmatch(r"kamotsu \S+ \(stage S0, build (sha256:[0-9a-f]{64})\)\n?", version)
    if not build:
        raise ValueError("expected the producing kamotsu build fingerprint")
    goals = [(name, digest) for name, _, digest in inventory]
    return tagged("base", canonical(dict(definitions=tagged("definitions", definitions), goals=goals,
                                        kernel=build[1], prelude=tagged("prelude", PRELUDE.read_bytes()), support=[])))


def validate(data, expected, inventory, selectors):
    report = evidence_wire.decode(data)
    if type(report) is not dict or report.keys() != expected.keys() | {"obligations", "translation_counts"}:
        raise ValueError("unexpected coverage fields")
    for key, value in expected.items():
        if type(report[key]) is not type(value) or report[key] != value:
            raise ValueError(f"coverage mismatch for {key} in {expected['package']}")
    rows = report["obligations"]
    if type(rows) is not list or len(rows) != len(inventory):
        raise ValueError("wrong coverage row count")
    counts = Counter()
    for i, (row, (name, kind, goal)) in enumerate(zip(rows, inventory), 1):
        if type(row) is not dict or row.keys() != ROW_KEYS:
            raise ValueError(f"unexpected fields at obligation {i}")
        if (row["id"], row["class"], row["goal_digest"]) != (name, kind, goal):
            raise ValueError(f"coverage differs at obligation {i}, expected {name} ({kind}, {goal})")
        if row["replayed"] is not True or row["open_reason"] is not None:
            raise ValueError(f"incomplete native replay for {name}")
        if row["evidence_profile"] not in (PROFILE_4, *PREPARED_PROFILES):
            raise ValueError(f"unexpected evidence profile for {name}")
        evidence_wire.require_selector(row["translation"], selectors)
        counts[row["translation"]] += 1
    histogram = report["translation_counts"]
    if type(histogram) is not dict or any(type(n) is not int for n in histogram.values()) or histogram != counts:
        raise ValueError("translation_counts disagree with replayed obligations")
    choices = [(row["id"], row["translation"], row["evidence_profile"]) for row in rows]
    digest = tagged("replay-rules", canonical(choices))
    if digest != REPLAY_RULES[expected["package"]]:
        raise ValueError(f"review changed replay rules for {expected['package']} ({digest})")
    return report


def compare_coverage(work, path, package="kvstore", *, kamotsu, definitions=None, controls=False):
    inventory = [s.split("\t") for s in (work / "inventory.tsv").read_text(encoding="utf-8").splitlines()]
    if not inventory or len({row[0] for row in inventory}) != len(inventory):
        raise ValueError(f"expected a nonempty inventory of unique {package} goals")
    defs = (work / "Defs.lean").read_bytes() if definitions is None else definitions.encode("utf-8")
    expected = dict(package=package, profile=PROFILE_4, source_tree=source_tree(package),
                    base=replay_base(kamotsu, defs, inventory), total=len(inventory), replayed=len(inventory),
                    open=0, open_reasons={}, definition_admission_error=None, unadmitted_definitions=[], generic_items=[])
    names, _, _ = evidence_wire.production_schema()
    selectors = {evidence_wire.schema.snake(name) for name in names}

    def check(data):
        return validate(data, expected, inventory, selectors)

    report = check(path.read_bytes())
    print(f"Matched the source tree, base and all {len(inventory)} ordered {package} goals with full reported replay.")
    if controls:
        from linked_report_controls import exercise
        exercise(report, check)
