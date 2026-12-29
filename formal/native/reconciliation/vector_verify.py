#!/usr/bin/env python3
"""Verify both grouped ARM64 links and check the arithmetic model in Lean.

Supply a fresh output directory. Only the maintainer tools are executed.
The images, source inventory and RUP certificates are data. The separate
qualify_collected.py --grouped command checks the timing claims.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory

if __package__:
    from . import (qualify_collected as studies, adaptive_verify as av, residual_verify,
                   vector_entry, vector_step, vector_commit, vector_scalar, vector_caller,
                   vector_isa, path_evidence, vector_execution, vector_result, vector_caller_isa,
                   vector_retail, vector_chain, vector_selector, vector_fields, delta_verify as delta)
else:
    import qualify_collected as studies
    import adaptive_verify as av
    import residual_verify
    import vector_entry
    import vector_step
    import vector_commit
    import vector_scalar
    import vector_caller
    import vector_isa
    import vector_execution
    import vector_result
    import vector_caller_isa
    import vector_retail
    import vector_chain
    import vector_selector
    import vector_fields
    import delta_verify as delta
    import path_evidence

q, require, blocked = studies, studies.require, studies.blocked
HERE = Path(__file__).resolve().parent
PRINTS = {name: (name, targets) for name, targets in {
    "BlockedTotals": "paymentBound addRow commitIff append acceptedBound publishedIndex "
                     "carryStep laneFold laneExact massBound combineExact scheduledExact "
                     "mergeExact byteExact paidExact checkedIff acceptedIff replay",
    "BlockedRow": "guardedSub guardedAdd priority flags feeTest tagTest selected amountTest "
                  "maskIff advanceRow firstCode tagBound addExact validatedCredits clearCons "
                  "clearIff sumsExact checkEq groupIff projected replay",
    "BlockedLoop": "rowCount pairCount cover orFold masksIff tagMass paymentsExact pairFold "
                   "boundedCarry pairMass amountExact creditMass reducedExact scheduleExact "
                   "remainingExact safeIff fullGroup storeExact nextExact project replay",
    "BlockedVSet": "decoded qWrite clearUpper bsl byteSum bytesZero byteMax word258 "
                   "word260 word271 word273 word278",
    "BlockedWords": "",
    "BlockedHelpers": "fetched batchDecoded extDecoded extShift extBytes extEffects",
}.items()}
DEPENDENCIES = ("Batch", "Spec", "Headroom", "Totals", "DeltaLedger", "DeltaChecked")
PRINTS.update({name: delta.PRINTS[name] for name in DEPENDENCIES})
PRINTS["BlockedSource"] = (
    "BlockedSource", "limbs restore inRange fitsIff credit status one coreRow checkedStepEq "
                     "accepted exactResult correspondence batch")
PRINTS["BlockedChain"] = (
    "BlockedChain", "concat widths laneOrder groupOrder order geometry checked pair refused "
                    "committed chain layout schedule run position million")
PRINTS["BlockedColumns"] = (
    "BlockedColumns", "readD littleEndian unpackD addExact adjusted drop take located wordAt "
                      "byteAt byteLane pairLane vector scalar groupLoad suffix tailLoad storedRead "
                      "decoded batch allReads readGroups readTail readCallExact readDriverExact million")


CHECKER = "reconciliation/grouped_reports"


def helper_bytes(batch, scalar):
    """Project the original bytes and instruction indices for Lean."""
    return studies.verify.run_checker(CHECKER, ["helper"], [batch, scalar])


def helper_source(evidence):
    projections = []
    for index, suffix in enumerate(("", "-rebuild")):
        for kind in ("chain", "slices"):
            image = evidence/("niuepay-vector"+suffix)/kind/"measure"
            digest, bodies = vector_isa.regions(image, kind)
            require(digest == studies.IMAGES[index][kind], "different helper image")
            projections.append(helper_bytes(bodies["batch"][1], bodies["scalar"][1]))
    require(len(set(projections)) == 1, "different linked helper instructions")
    return projections[0]


def sources_for(evidence):
    package = evidence/"niuepay-machine/collected/package"
    core = delta.delta_core
    program, digest = core.room.carry_core.read(package)
    require(digest == "sha256:1ec79b56f10693b39244fbd30f0a8d396d02d0e4b9c0302f62f265a7e15cd1e4",
            "changed reconciliation Core")
    patterns = core.patterns()
    sizes = [core.check_function(program, fid, patterns[fid]) for fid in (core.source.ADD, core.source.ONE)]
    require(sizes == [16, 131], "changed checked helpers")
    text = delta.delta_checked.render(delta.delta_checked.project(program)).encode()
    require(sha256(text).hexdigest() == "4cea55c5f52fe746f2119749b94e9374b111a8708ca8f2c79cd94289cfbb0df0",
            "different checked Core expressions")
    generated = {"DeltaChecked": text, "BlockedWords": helper_source(evidence)}
    return {k: generated[k] if k in generated else (HERE/(k+".lean")).read_bytes() for k in PRINTS}


def prove(evidence, out, lean_bin):
    out.mkdir()
    sources = sources_for(evidence)
    version, modules = residual_verify.prove(sources, out, lean_bin, prints=PRINTS)
    return dict(version=version, modules=modules, reports=sum(len(r["theorems"]) for r in modules.values()))


def source(evidence):
    original = av.release(evidence/"niuepay-machine/collected", "collected")
    generated = blocked.kernel(evidence)
    digest = sha256(generated).hexdigest()
    require(digest == blocked.BUILD.source, "changed grouped source")
    for suffix in ("", "-rebuild"):
        for kind in ("chain", "slices"):
            root = evidence/("niuepay-vector"+suffix)/kind
            for file, pin in (("kernel.c", digest), ("kernel.o", blocked.BUILD.obj)):
                data = path_evidence.read_regular(root/file, 0x20000, "bad grouped input")
                require(sha256(data).hexdigest() == pin, "changed grouped input")
    return dict(original=original, emitted=blocked.collected.BUILD.source, grouped=digest,
                object_sha256=blocked.BUILD.obj)


def link(evidence, index, kind):
    require(index in (0, 1) and kind in ("chain", "slices"), "unknown link")
    folder = evidence/("niuepay-vector"+("-rebuild" if index else ""))/kind
    path = folder/"measure"
    digest = studies.IMAGES[index][kind]
    raw = path_evidence.read_regular(path, 0x100000, "grouped binary")
    require(sha256(raw).hexdigest() == digest, "changed grouped image")
    controls = blocked.vector_control.audit(evidence/"niuepay-collected"/kind/"measure", path, kind)
    require(controls["after"]["image_sha256"] == digest and
            controls["after"]["rust_sha256"] == blocked.BUILD.rust[kind], "wrong comparison")
    with TemporaryDirectory() as scratch:
        image = Path(scratch)/"measure"
        image.write_bytes(raw)
        linked, start, batch, frame = vector_entry.load_image(image, kind)
        if kind == "chain":
            vector_caller._bind(linked, batch)
            vector_caller._canonical(raw)
            vector_caller._constants(linked)
        scalar_start, scalar = linked.symbol("_mk_fn7")
        require(frame == 1088, "incorrect stack depth")
        hashes = dict(batch=sha256(batch).hexdigest(), scalar=sha256(scalar).hexdigest())
    result = dict(image_sha256=digest, kind=kind, hashes=hashes, entry=start,
                  scalar_entry=scalar_start, frame=frame, rust=controls)
    if index:
        result["comparison"] = q.verify.compare_images(evidence/"niuepay-vector"/kind/"measure", path)
    return result


def paths(image, kind):
    reports = {}
    for name, module in (("entry", vector_entry), ("step", vector_step),
                         ("commit", vector_commit), ("scalar", vector_scalar),
                         ("result", vector_result), ("selector", vector_selector)):
        reports[name] = module.audit(image, kind, mutations=True)
    if kind == "chain":
        reports["caller"] = vector_caller.audit(image, kind, mutations=True)
    return reports


def check_report(links, kind, reports):
    """Bind independent solver, decoder and execution reports to both links."""
    require(kind in ("chain", "slices"), "unknown link")
    data = studies.verify.encoded(dict(reports, links=links))
    return json.loads(studies.verify.run_checker(CHECKER, [kind], [data]))


def verify_link(evidence, kind, sail, proofs, out):
    image = evidence/"niuepay-vector"/kind/"measure"
    links = [link(evidence, i, kind) for i in (0, 1)]
    reports = dict(paths=paths(image, kind), execution=vector_execution.audit(image, kind))
    reports["fields"] = vector_fields.audit(image, kind, sail, mutations=True)
    reports["isa"] = vector_isa.audit(image, kind, sail, proofs/kind)
    if kind == "chain":
        reports.update(caller_isa=vector_caller_isa.audit(image, kind, sail, proofs/"caller"),
                       retail=vector_retail.audit(image), fixture=vector_chain.audit(image, kind, mutations=True))
    return save_link(links, kind, reports, out)


def save_link(links, kind, reports, out):
    # JSON normalizes integer indices and tuples identically on direct replay.
    reports = json.loads(json.dumps(reports, allow_nan=False))
    data = check_report(links, kind, reports)
    q.write(out/(kind+".json"), dict(links=links, **reports))
    return data


def qualify(evidence, output, sail, proofs, lean_bin):
    output.mkdir()
    original = source(evidence)
    lean = prove(evidence, output/"lean", lean_bin)
    q.write(output/"lean.json", lean)
    result = dict(source=original, lean_reports=lean["reports"], lean=lean["version"])
    for kind in ("chain", "slices"):
        result[kind] = verify_link(evidence, kind, sail, proofs, output)
    q.write(output/"summary.json", result)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("evidence", "output", "sail", "proofs", "lean-bin"):
        parser.add_argument("--"+key, type=Path, required=True)
    print(json.dumps(qualify(**vars(parser.parse_args())), indent=2))

