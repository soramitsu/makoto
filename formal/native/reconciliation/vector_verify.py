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


def helper_bytes(batch, scalar):
    """Preserve image byte order. Lean checks the projected code and operands."""
    require((len(batch), len(scalar)) == (422*4, 1527*4), "wrong helper region size")
    # EXT, Sail decoder clause 205. Leave Q and all operands to Lean.
    ext = [i for i in range(1527) if
           int.from_bytes(scalar[4*i:4*i+4], "little") & 0xbfe08400 == 0x2e000000]
    require(len(ext) == 16, "incomplete EXT inventory")

    def rows(code, sites):
        return ",\n   ".join(str((i, *code[4*i:4*i+4])) for i in sites)

    return ("import Std\nnamespace NiuePay.BlockedWords\n"
            "abbrev Site := Nat × BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8\n"
            "def batch : List Site :=\n  [" + rows(batch, (258, 260, 271, 273, 278)) + "]\n"
            "def scalar : List Site :=\n  [" + rows(scalar, ext) + "]\n"
            "end NiuePay.BlockedWords\n").encode()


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


# The first three checks cover disjoint intervals of the same 422 words.
# Result and selector reason about the same 1,527 words as scalar.
PATH_CONTROLS = dict(entry=20, step=13, commit=19, scalar=18, result=10, selector=3)


def check_links(links, kind):
    require(len(links) == 2, "missing rebuild")
    for idx, item in enumerate(links):
        require(item["image_sha256"] == studies.IMAGES[idx][kind] and item["kind"] == kind
                and item["hashes"]["batch"] == blocked.BUILD.batch[kind]
                and item["frame"] == 1088 and item["rust"]["after"]["image_sha256"] == item["image_sha256"]
                and item["rust"]["after"]["rust_sha256"] == blocked.BUILD.rust[kind],
                "unbound measured link")
        require(all(item[k] == links[0][k] for k in ("entry", "scalar_entry", "hashes")),
                "different functions on rebuild")
    comparison = links[1]["comparison"]
    require(comparison["image_sha256"] == links[0]["image_sha256"] and
            comparison["rebuild_sha256"] == links[1]["image_sha256"] and comparison["sections"] == 16
            and comparison["function_sha256"] == links[0]["hashes"]["batch"]
            and comparison["entry"] == hex(links[0]["entry"]), "different linked sections")
    return links[0]


def check_paths(links, kind, reports):
    primary = check_links(links, kind)
    counts = dict(PATH_CONTROLS)
    if kind == "chain":
        counts["caller"] = 16
    require(reports.keys() == counts.keys(), "incomplete path inventory")
    for label, item in reports.items():
        require(item["image_sha256"] == primary["image_sha256"] and item["kind"] == kind and
                item["batch_sha256"] == primary["hashes"]["batch"], "different path image")
        if label != "caller":
            require(item["entry"] == primary["entry"], "wrong batch address")
        if label in ("commit", "scalar", "result", "selector"):
            require(item["scalar_sha256"] == primary["hashes"]["scalar"] and
                    item["scalar_entry"] == primary["scalar_entry"], "wrong scalar function")
        controls = item.get("mutations", item.get("rejected", {}))
        require(len(controls) == counts[label], "missing path controls "+label)
    entry, step, commit = (reports[k] for k in ("entry", "step", "commit"))
    require([r["words"] for r in (entry, step, commit)] == [82, 208, 132] and
            entry["ranges"] == [[0, 71], [412, 421]] and
            entry["handoffs"] == {"381": [0, 255], "72": [256, 65535]} and
            step["source_sha256"] == vector_step.SOURCE_SHA and
            step["step_rows"]*step["iterations"] == step["group_rows"] == 256 and
            step["step_bytes"] == 400 and step["accumulators"] == 11 and len(commit["guards"]) == 7
            and "loop layout" in commit["checks"]["merge"], "unbound grouped batch")
    scalar, result, selector = (reports[k] for k in ("scalar", "result", "selector"))
    require(scalar["checked"] == 1055 and scalar["unreachable"] == 472 and
            scalar["words"] == 1527 and len(scalar["guards"]) == 12 and
            scalar["joint_frame"] == entry["frame_including_scalar"] == primary["frame"] and
            scalar["return_address"] == primary["entry"] + 412*4 and
            all(scalar[k] == result[k] for k in ("checked", "unreachable", "guards", "paths"))
            and sum(scalar["paths"].values()) == 55 and result["result_refutations"] == 64
            and result["carry_identities"] == 2, "incomplete scalar refinement")
    require((selector["sample_words"], selector["sample_bytes"], selector["comparisons"],
             selector["sample_at"], selector["mixed_at"], selector["entry_paths"])
            == (577, 257, 256, 1024, 96, 21), "different selector")
    return dict(controls=sum(counts.values()), batch=422, scalar=1527, unreachable=472,
                scalar_paths=55, arithmetic_refutations=64, frame=primary["frame"])


def check_chain(primary, reports):
    caller, proof = reports["caller"], reports["caller_isa"]
    retail, fixture = reports["retail"], reports["fixture"]
    for item in (caller, proof, retail, fixture):
        require(item["kind"] == "chain" and item["image_sha256"] == primary["image_sha256"],
                "different chain")
    require(caller["changed"] == proof["changed"] and len(proof["changed"]) == 12 and
            caller["words"] == proof["words"] == 479 and
            caller["layout"]["separated_pairs"] == 33 and caller["layout"]["stack_bytes"] == 1456
            and caller["layout"]["panic_bytes"] == 816 and caller["driver"]["failure_edges"] == 32
            and len(proof["sleigh"]["certificates"]) == 17, "incomplete caller checks")
    ranges = [[lo, min(lo+65535, 1000000)] for lo in range(0, 1000000, 65535)]
    require(retail["runs"]["return"]["calls"] == caller["driver"]["calls"] == ranges and
            tuple(retail["totals"]) == vector_retail.EXPECTED and len(retail["prefixes"]) == 17
            and retail["runs"]["resolver"]["final"] == 1 and retail["runs"]["diagnostic"]["final"] == 0,
            "incomplete retail execution")
    cases = fixture["cases"]
    require(fixture["batch_sha256"] == primary["hashes"]["batch"] and
            fixture["scalar_sha256"] == primary["hashes"]["scalar"] and len(fixture["rejected"]) == 8 and
            {k: (c["accepted"], c["code"]) for k, c in cases.items()} ==
            dict(success=(1000000, 0), first=(0, 1), after_full=(65535, 2), last=(999999, 6)) and
            sum(len(c["observations"]) for c in cases.values()) == 35, "incomplete carry execution")
    return dict(calls=16, rows=1000000, mismatch_edges=32, observed_ledgers=35,
                caller_words=479, stack_bytes=1456, panic_bytes=816, separated_pairs=33,
                outbound=caller["boundaries"])


def check_report(links, kind, reports):
    primary = check_links(links, kind)
    info = check_paths(links, kind, reports["paths"])
    isa, execution = reports["isa"], reports["execution"]
    for result in (isa, execution):
        require(result["image_sha256"] == primary["image_sha256"] and result["kind"] == kind
                and result["hashes"] == primary["hashes"], "unbound instruction checks")
    require(execution["cases"] == sum(execution["statuses"].values()) == 246 and
            set(map(int, execution["statuses"])) == set(range(8)), "missing whole-batch cases")
    emu = isa["emulation"]
    require(all(emu[n]["words"] == info[n] and emu[n]["steps"] == info[n]*16
                for n in ("batch", "scalar")), "incomplete emulation")
    require(isa["sail"]["base_sha256"] == vector_isa.BASE_SHA and
            sum(isa["sail"]["masks"].values()) == 1949 and
            isa["sleigh"]["explicit_v_set"] == isa["sail"]["v_set"] ==
            json.loads(json.dumps(vector_isa.VSET)), "wrong instruction coverage")
    fields = reports["fields"]
    coverage = fields["coverage"]
    require(fields["image_sha256"] == primary["image_sha256"] and fields["kind"] == kind and
            fields["batch_sha256"] == primary["hashes"]["batch"] and
            fields["scalar_sha256"] == primary["hashes"]["scalar"] and
            fields["sail_sha256"] == isa["sail"]["sha256"] and
            fields["masks"] == isa["sail"]["masks"] and fields["words"] == 1949 and
            coverage["operands"] == 4810 and coverage["fields"] == 11393 and
            len(fields["rejected"]) == 20, "different operand evidence")
    info["controls"] += len(fields["rejected"])
    info["operand_checks"] = coverage
    modules = [isa]
    if kind == "chain":
        info.update(check_chain(primary, dict(reports, caller=reports["paths"]["caller"])))
        info["controls"] += 8
        modules.append(reports["caller_isa"])
    regions = {}
    receipts = 0
    for module in modules:
        model = module["sleigh"]
        require(module["sail"]["sha256"] == vector_isa.sail.SHA256 and
                model["sla"] == vector_isa.sl.SLA and model["pspec"] == vector_isa.sl.PSPEC
                and not (model["regions"].keys() & regions.keys()), "different instruction model")
        regions.update(model["regions"])
        receipts += len(model["certificates"])
    words = sum(row["words"] for row in regions.values())
    require(words == 1949+info.get("caller_words", 0) and receipts == (79 if kind == "chain" else 62),
            "incomplete independent comparison")
    return dict(info, words=words, certificates=receipts, emulated_steps=31184, batches=246,
                pcode=sum(r["pcode"] for r in regions.values()),
                local_paths=sum(r["local_paths"] for r in regions.values()),
                helpers=sum(r["helpers"] for r in regions.values()), v_set=3,
                images=[item["image_sha256"] for item in links], hashes=primary["hashes"])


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

