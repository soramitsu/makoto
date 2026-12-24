"""Check the published borrow observations and proof manifests without invoking Lean or kamotsu."""
import argparse
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
import json
from pathlib import Path

import borrow_chain as chain
import borrow_gate as gate
import borrow_indices as indices
import borrow_sequence as sequence

COMPILER = "397fa13b7835d1847ee53d1553a181b15cdf76d772ef35d3f4295d0febeae3c3"


def digest(raw):
    return sha256(raw).hexdigest()


def compare_report(bundle, name, expected):
    data = (json.dumps(expected, sort_keys=True, indent=2)+"\n").encode()
    if (bundle/f"borrow-{name}.json").read_bytes() != data:
        raise ValueError(f"{name} report differs from regenerated manifest")


def lean_sources(batch, inputs):
    support = {module: chain.check.SUPPORT[module] for module in chain.SUPPORT}
    if batch is gate:
        support["Makoto.V2"] = chain.check.SUPPORT["Makoto.V2"]
        support["Makoto.Proof.Termination"] = chain.check.LEAN/"Makoto"/"Proof"/"Termination.lean"
    sources = {name.replace(".", "/")+".lean": digest(path.read_bytes())
               for name, path in support.items()}
    for name in chain.BASE:
        sources[name+".lean"] = digest((chain.nested.HERE/(name+".lean")).read_bytes())
    generated = batch.generate(inputs)
    for name in batch.MODULES:
        raw = (generated[name].encode() if name in generated
               else (chain.HERE/(name+".lean")).read_bytes())
        sources[name+".lean"] = digest(raw)
    audit = "import AxiomCheck\nimport "+batch.MODULES[-1]+"\n"
    audit += "".join(f"run_cmd checkNativeProofAxioms ``Makoto.S1.{n}\n" for n in batch.NAMES)
    sources["Audit.lean"] = digest(audit.encode())
    if (len(sources) != len(support)+len(chain.BASE)+len(batch.MODULES)+1
            or len(batch.NAMES) != len(set(batch.NAMES))):
        raise ValueError("duplicate proof module or conclusion")
    return sources


def check_proofs(bundle, compiler, name, batch):
    mode = argparse.Namespace(bundle=bundle, dispatch=None, kamotsu=None, save=None)
    with redirect_stdout(StringIO()):
        inputs = chain.collect(None, mode, batch)
    definitions = (chain.HERE/"Definitions.lean.inc").read_text()
    if digest(definitions.encode()) != gate.DECLARATIONS:
        raise ValueError("different declarations")
    log = (bundle/f"borrow-{name}.log").read_text().splitlines()
    expected = [f"Checking native releases with compiler SHA256 {compiler}"]
    for case, _, _, count, missing in batch.cases():
        raw, inventory, _ = inputs[case]
        rows = json.loads(inventory)["goals"]
        chain.production.verified_statements(definitions,
            [(r["id"], r["digest"], r["statement"]) for r in rows])
        expected.append(f"{case} matched {count} obligations and {len(raw)} Core bytes.")
        expected.append(f"Native release refused with open goals {missing}" if missing else
                        f"Verified native makoto-linear/4 release, {count} receipts and identical locked rebuild")
    sources = lean_sources(batch, inputs)
    compare_report(bundle, name, {"kamotsu": compiler, "core": batch.PINS, "inventory": batch.INVENTORIES,
                                  "sources": sources, "conclusions": batch.NAMES})
    completed = [f"Replayed all modules and audited the assumptions of {len(batch.NAMES)} conclusions.",
                 f"Checked {len(sources)} modules, {len(batch.GENERAL)} general and "
                 f"{len(batch.EXAMPLES)} example conclusions."]
    lines = [s for s in log if not s.startswith(("   Compiling ", "    Finished "))]
    checked = ["Checking "+s.removesuffix(".lean").replace("/", ".") for s in sources]
    if (lines[:len(expected)] != expected or lines[-2:] != completed
            or sorted(lines[len(expected):-2]) != sorted(checked)):
        raise ValueError(f"{name} verification log differs from module or release inventory")
    print(f"{name} matched {len(sources)} Lean source hashes, {len(batch.NAMES)} conclusions"
          f" and {len(inputs)} observations.")
    return inputs


def coverage_entry(row, number, k):
    ok = number != 12 or k < 6
    profile = "makoto-linear/4" + ("-field-slice/1" if number in (9, 10) else "")
    method = ("bounds" if number in (4, 5, 7, 11, 14) else
              "congruence" if number in (12, 13) else "direct")
    return {"class": row["class"], "goal_digest": row["digest"], "id": row["id"],
            "replayed": ok, "evidence_profile": profile if ok else None,
            "translation": method if ok else None,
            "open_reason": None if ok else
                "no bounded linear refutation; omitted premise: unsupported nested quantifier"}


def check_indices(bundle, compiler, programs):
    definitions = (chain.HERE/"Definitions.lean.inc").read_text()
    series, original, source = programs["Series"]
    expected = json.loads(original)["goals"]
    rows = []
    lines = [f"Checking native coverage with compiler SHA256 {compiler}"]
    for k in [1]+[i for i in indices.INDICES if i != 1]:
        root = bundle/"s1"/"nested-indices"
        src = (root/f"Index{k}.mkt").read_bytes()
        raw = (root/f"Index{k}.core.json").read_bytes()
        inventory = (root/f"Index{k}.inventory.json").read_bytes()
        info = json.loads(inventory)
        if (src != chain.nested.change(source, indices.MARK, indices.MARK.replace(b"1", str(k).encode()))
                or raw != indices.shifted(series, source, k)
                or inventory != chain.production.canonical(info)
                or set(info) != {"core", "goals", "rules"} or info["rules"] != 2
                or info["core"] != chain.production.tagged("core", raw)):
            raise ValueError(f"changed observation for index {k}")
        indices.compare(definitions, expected, info, k)
        if k in (1, 6) and programs["Series" if k == 1 else "Late"] != (raw, inventory, src):
            raise ValueError(f"mismatched byte link for index {k}")
        coverage = [coverage_entry(r, i, k) for i, r in enumerate(info["goals"], 1)]
        rows.append({"index": str(k), "source": digest(src), "core": digest(raw),
                     "inventory": digest(inventory), "coverage": coverage})
        lines.append(f"Index {k} matched Core, 16 statements and {16 if k < 6 else 15} successful replays.")
    compare_report(bundle, "indices", {"kamotsu": compiler,
                   "results": sorted(rows, key=lambda r: int(r["index"]))})
    log = (bundle/"borrow-indices.log").read_text().splitlines()
    if lines != [s for s in log if not s.startswith(("   Compiling ", "    Finished "))]:
        raise ValueError("different native index coverage log")
    print("Matched 12 indexed programs, 192 formulas and 186 successful native coverage records.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bundle", required=True, type=Path)
    parser.add_argument("--compiler-sha256", default=COMPILER,
                        help="expected digest for a different frozen compiler build")
    args = parser.parse_args()
    check_proofs(args.bundle, args.compiler_sha256, "chain", chain)
    programs = check_proofs(args.bundle, args.compiler_sha256, "sequence", sequence)
    if programs != check_proofs(args.bundle, args.compiler_sha256, "gate", gate):
        raise ValueError("gate and sequence have different programs")
    check_indices(args.bundle, args.compiler_sha256, programs)
    print("Offline consistency check complete. No proof or compiler execution was performed.")


if __name__ == "__main__":
    main()
