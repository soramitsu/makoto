"""Transport for the native AdvSIMD selector and conversion checks."""
from dataclasses import asdict
import json

import dispatch_c
import dispatch_audit as audit
import operand_proofs as proof
from open_operands import abi, dims, read


GROUP = "A64_DataProcFPSIMD"
VECTOR = "zexecute_aarch64_instrs_vector_"
CONVERTERS = tuple(VECTOR+"arithmetic_unary_fp16_conv_"+s for s in
                   ("float_bulk_sisd","float_tieaway_sisd","int_sisd"))
SHADOW = {84,85,406}
PACKAGE = "reconciliation/vector_selectors"


def definitions(model, spans, names):
    return proof.serialized({key:model[spans[key]].decode() for key in names if key in spans})


def selected(packet, arm, model):
    _, archive = dims.pinned(arm/"compiler/execution-formals", abi.REPORT)
    groups, misses, roots = dispatch_c.read_source(packet/"inputs/new/arm-v9.4-a")
    spans = abi.census.index(model)

    def rows(key):
        return dispatch_c.Reader(key, model[spans["z__Decode"+key]]).read()

    emitted, miss = rows(GROUP)
    routes, _ = rows("A64")
    dispatch = dict(source=[asdict(r) for r in groups[GROUP]], expected=misses[GROUP],
                    emitted=[asdict(r) for r in audit.converted(emitted)], miss=miss,
                    roots=roots["A64"], routes=audit.converted_routes(routes))
    records = json.loads(archive["sites.json"])
    names = {r.target for r in groups[GROUP]}
    targets = {records[k]["target"] for k in names if records.get(k)}
    data = proof.run_checker(PACKAGE, ["select"], [
        proof.serialized(dispatch), archive["sites.json"], definitions(model, spans, names | targets)])
    pairs, bindings = json.loads(data)
    for row in bindings:
        row["fields"] = list(map(tuple, row["fields"]))
    by_tag = {r["tag"]:r for r in bindings}
    return {word:by_tag[tag] for word, tag in pairs}, bindings


def bind(packet, model, sites):
    base = packet/"inputs/new/arm-v9.4-a"
    pin = dict(abi.source.pin.arm(base,"new")[0]["inputs"])["src/instrs64.sail"]
    source = read(base/"src/instrs64.sail", 12<<20, pin)
    names = set(CONVERTERS) | {row["inner"] for row in sites}
    bodies = definitions(model, abi.census.index(model), names)
    return json.loads(proof.run_checker(PACKAGE, ["bind"], [source, bodies, proof.serialized(sites)]))
