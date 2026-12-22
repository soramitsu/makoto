"""Measure agreement of the index theorem with fresh Core and native proof replay."""
import argparse
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import borrow_chain as chain
import borrow_gate as gate

INDICES = [*range(8), 10, 255, 65536, 18446744073709551615]
MARK = b"p.right.bytes[1] ="


def shifted(raw, source, k):
    """Rebuild the exact Core bytes, including every shifted source span."""
    graph = json.loads(raw)
    offset = source.index(MARK)+MARK.index(b"1")
    width = len(str(k))-1

    def spans(item):
        if isinstance(item, dict):
            if "span" in item:
                for key in ("lo", "hi"):
                    if item["span"][key] > offset:
                        item["span"][key] += width
            for child in item.values():
                spans(child)
        elif isinstance(item, list):
            for child in item:
                spans(child)

    spans(graph)
    literal = graph["fns"][7]["body"][7]["kind"]["BoundsCheck"]["index"]["Const"]["Int"]
    if literal != {"ty": "Usize", "value": "1"}:
        raise ValueError("different Core literal")
    literal["value"] = str(k)
    return chain.production.canonical(graph)


def compare(definitions, expected, info, k):
    rows = info["goals"]
    chain.production.verified_statements(definitions,
        [(r["id"], r["digest"], r["statement"]) for r in rows])
    for i, (a, b) in enumerate(zip(expected, rows, strict=True), 1):
        predicted = deepcopy(a)
        term = a["statement"]
        if i in gate.CHANGED:
            key, before = gate.CHANGED[i]
            if key != a["id"] or term.count(before) != 1:
                raise ValueError("different theorem or index position")
            term = term.replace(before, before.replace("(1 : Int)", f"({k} : Int)"))
            literal = predicted["claim"][1] if i == 12 else predicted["hyps"][17][2]
            if literal != ["int", "1"]:
                raise ValueError("different raw index in formula")
            literal[1] = str(k)
            predicted["statement"] = term
            predicted["digest"] = b["digest"]  # recomputed by verified_statements above
        if predicted != b:
            raise ValueError(f"index {k} differs in goal {i}")


def measure(work, args):
    tool = args.kamotsu.resolve(strict=True)
    digest = sha256(tool.read_bytes()).hexdigest()
    print(f"Checking native coverage with compiler SHA256 {digest}", flush=True)
    exe = None
    if args.bundle is None:
        exe = chain.production.observer(work, chain.nested.HERE/"production.rs", False,
                                        extra_crates=("makoto_core", "serde_json"))
    if args.save:
        args.save.mkdir()
    definitions = (chain.HERE/"Definitions.lean.inc").read_text()
    if sha256(definitions.encode()).hexdigest() != gate.DECLARATIONS:
        raise ValueError("different type declarations")
    source = next(iter(gate.cases()))[1]
    results = []
    for k in [1]+[i for i in INDICES if i != 1]:
        variant = chain.nested.change(source, MARK, MARK.replace(b"1", str(k).encode()))
        if exe:
            raw, info = chain.production.observe(exe, work, variant, b"", aggregate=True,
                flow_count=16, definitions=definitions)
            inventory = chain.production.canonical(info)
        else:
            folder = args.bundle/"s1"/"nested-indices"
            if (folder/f"Index{k}.mkt").read_bytes() != variant:
                raise ValueError("different source")
            raw = (folder/f"Index{k}.core.json").read_bytes()
            inventory = (folder/f"Index{k}.inventory.json").read_bytes()
            info = json.loads(inventory)
        if (set(info) != {"core", "goals", "rules"} or info["core"] != chain.production.tagged("core", raw)
                or info["rules"] != 2
                or chain.production.canonical(info) != inventory):
            raise ValueError("different Core id or non-canonical observation")
        if k in (1, 6):
            key = "Series" if k == 1 else "Late"
            gate.statements({key: (raw, inventory, variant)}, key, definitions)
        if k == 1:
            baseline, expected = raw, info["goals"]
        if shifted(baseline, source, k) != raw:
            raise ValueError(f"unexpected change in Core at index {k}")
        compare(definitions, expected, info, k)
        cover = chain.nested.coverage(tool, variant)
        actual = [(c["id"], c["class"], c["goal_digest"], c["replayed"]) for c in cover]
        wanted = [(r["id"], r["class"], r["digest"], k < 6 or r["id"] != gate.CHANGED[12][0])
                  for r in info["goals"]]
        if actual != wanted:
            raise ValueError(f"native result differs from index theorem at {k}")
        specialized = [c["id"] for c in cover if c.get("evidence_profile") ==
                       "makoto-linear/4-field-slice/1"]
        if specialized != [chain.nested.FIRST, chain.nested.SECOND]:
            raise ValueError("different nested slice profile")
        results.append({"index": str(k), "source": sha256(variant).hexdigest(),
                        "core": sha256(raw).hexdigest(), "inventory": sha256(inventory).hexdigest(),
                        "coverage": cover})
        if args.save:
            (args.save/f"Index{k}.mkt").write_bytes(variant)
            (args.save/f"Index{k}.core.json").write_bytes(raw)
            (args.save/f"Index{k}.inventory.json").write_bytes(inventory)
        print(f"Index {k} matched Core, 16 statements and {sum(c['replayed'] for c in cover)} "
              "successful replays.", flush=True)
    if digest != sha256(tool.read_bytes()).hexdigest():
        raise ValueError("different compiler")
    return {"kamotsu": digest, "results": sorted(results, key=lambda r: int(r["index"]))}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kamotsu", type=Path, required=True)
    parser.add_argument("--bundle", type=Path, help="read BUNDLE/s1/nested-indices")
    parser.add_argument("--report", required=True, type=Path)
    parser.add_argument("--save", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory(prefix="borrow-indices-") as tmp:
        report = measure(Path(tmp), args)
    with args.report.open("x", encoding="utf-8") as out:
        json.dump(report, out, indent=2, sort_keys=True)
        out.write("\n")


if __name__ == "__main__":
    main()
