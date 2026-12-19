"""Rebuild and certify independent A64 instruction checks for the grouped callers.

The 479 inputs are actual instruction bytes at unslid addresses, including
the moved assertion and both counter exits. Sail checks the encoding family.
SLEIGH supplies the independent sequential effects. The comparison observes
the two memory events of LDADD without proving concurrency or atomicity.
No object code from the timing image or proof archive is executed.
"""
import argparse
from collections import Counter
from hashlib import sha256
from importlib.metadata import version
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import z3 as z

if __package__:
    from . import arm, image_integrity as integrity, isa_runtime as rt, isa_sail as sail
    from . import isa_sleigh as sl, path_evidence, vector_caller as vc
else:
    import arm
    import image_integrity as integrity
    import isa_runtime as rt
    import isa_sail as sail
    import isa_sleigh as sl
    import path_evidence
    import vector_caller as vc

check = rt.check


def decode(data):
    regions, fetched = {}, set()
    for name, pcs in vc.REGIONS.items():
        ops = []
        for source in pcs:
            pc = vc._move(source)
            op = rt.instruction(data, pc)
            check(pc not in fetched and op.ins.address == rt.BASE+pc and
                  op.ins.size == 4 and op.ins.bytes == data[pc:pc+4], "caller fetch")
            ops.append(op)
            fetched.add(pc)
        regions[name] = ops
    check(len(fetched) == 479 and {n: len(b) for n, b in regions.items()} ==
          dict(closure=281, adapter=77, thunk=10, handler=91, counter=20), "caller coverage")
    return regions


def encodings(path, regions):
    raw = path_evidence.read_regular(path, 3*1024*1024, "invalid Sail file")
    check(sha256(raw).hexdigest() == sail.SHA256, "wrong Sail revision")
    clauses = sail.patterns(raw.decode())
    names = {**sail.SPELLINGS, 525: "ldadd", 90: "blr"}
    counts, overlaps, counter = Counter(), Counter(), Counter()
    for name, ops in regions.items():
        for op in ops:
            word = int.from_bytes(op.ins.bytes, "little")
            hits = [r for r in clauses if word & r[0] == r[1]]
            ids = tuple(h[2] for h in hits)
            check(ids and 661 not in ids and (len(ids) == 1 or ids == (83, 84, 772)),
                  f"ambiguous Sail instruction at {op.ins.address:#x}")
            tag = ids[0]
            values = sail.extract(hits[0], word, spellings=names)
            check(op.ins.mnemonic in names[tag].split(), "Sail family mismatch")
            if tag == 525:
                check(values == dict(Rt=9, Rn=9, opc=0, Rs=10, R=0, A=0, size=3),
                      "wrong atomic fields")
            if tag == 90:
                check(values["Rn"] == 9 and values["A"] == 0, "wrong resolver fields")
            if name == "counter":
                counter[tag] += 1
            if len(ids) > 1:
                overlaps[str(ids)] += 1
            counts[tag] += 1
    check(counter == vc.relocated.MASKS and counts[525] == counts[90] == 1 and
          counts.total() == 479, "wrong caller encoding inventory")
    return dict(commit=sail.COMMIT, sha256=sail.SHA256, clauses=len(clauses),
                masks={str(k): v for k, v in sorted(counts.items())}, overlaps=dict(overlaps))


def certify(regions, proof, cadical):
    model = sl.Model()
    if cadical:
        proof.mkdir()
    check(proof.is_dir() and not proof.is_symlink(), "invalid proof directory")
    receipts, stats = {}, {}
    for name, effects in regions.items():
        pending, counts, digest = [], Counter(), sha256()
        for index, effect in enumerate(effects):
            raw = bytes(effect.ins.bytes)
            digest.update(raw)
            ops, paths, helpers = sl.compare(model, raw, effect, pending)
            counts.update(words=1, pcode=ops, local_paths=paths, helpers=helpers)
            if len(pending) == 32 or index+1 == len(effects):
                # A disjunction retains each counterexample even when
                # consecutive words share names for their inputs.
                label = f"{name}-{index+1-len(pending)}-{index}"
                cnf = sl.Circuit().dimacs(z.Or(*pending))
                receipts[label] = path_evidence.certify(cnf, proof/label, cadical, 600)
                pending.clear()
        stats[name] = dict(counts, sha256=digest.hexdigest())
    check(sum(v["words"] for v in stats.values()) == 479 and
          all(v["helpers"] == 0 for v in stats.values()) and len(receipts) == 17,
          "incomplete caller evidence")
    path_evidence.inventory(proof, set(receipts))
    return dict(language=sl.LANGUAGE, sla=sl.SLA, pspec=sl.PSPEC, regions=stats,
                certificates=receipts)


def audit(image, kind, sail, proof, cadical=None):
    check(kind == "chain", "expected chain driver")
    data = path_evidence.read_regular(image, 0x100000, "invalid chain image")
    with TemporaryDirectory(prefix="caller-isa-") as folder:
        p = Path(folder) / "measure"
        p.write_bytes(data)
        linked = arm.Image(p)
        batch = arm.linked(p)
    vc._bind(linked, batch)
    vc._constants(linked)
    changed = vc._canonical(data)
    op, size, limit, n = integrity.words(data, 2040, 4)
    check((op, size) == (29, 16) and limit+n == len(data), "signature extent")
    integrity.check_signature(data, limit, executable_size=linked.text.size)
    regions = decode(data)
    masks = encodings(sail, regions)
    checks = certify(regions, proof, cadical)
    return dict(kind=kind, image_sha256=sha256(data).hexdigest(), batch_sha256=sha256(batch).hexdigest(),
                changed=changed, words=479, sail=masks, sleigh=checks,
                versions={k: version(k) for k in ("pypcode", "capstone", "z3-solver")})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ("image", "sail", "proof"):
        parser.add_argument("--"+option, type=Path, required=True)
    parser.add_argument("--kind", choices=["chain"], default="chain")
    parser.add_argument("--cadical", type=Path, help="generate and replay new certificates")
    print(json.dumps(audit(**vars(parser.parse_args())), indent=2))

