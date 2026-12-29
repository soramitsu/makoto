"""Qualify the A64 SIMD FPToFixed primitive and its exceptional exits."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import itertools
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import concrete_vector as vector
import integrated_build as build
import integrated_float_trials as trial
import integrated_policy as policy
import operand_proofs as proof
import execution_dimensions as dims
from execution_dimensions import abi, check, read

REPORT = "bd1286c269ea12e1ac80ac22eb725d53a3f1eba55a0a0b2254e812deb6bc95b1"
FALSE = ["generated .nearestEven (-7) 2 = (-3,true)",
         "generated .nearestEven (-5) 2 = (-3,true)",
         "generated .nearestAway (-5) 2 = (-2,true)",
         "generated .zero (-1) 3 = (-1,true)",
         "generated .negative (-1) 3 = (0,true)",
         "generated .positive 1 3 = (0,true)",
         "emittedSat 16 true (-1) = (65535,false)",
         "emittedSat 16 false 32768 = (32767,false)",
         "test (-2) 0 = true","test (-2) 7 = false",
         "mask 52 = 2^51-1","cSlice 31744 10 5 = 30",
         "finalEvent true true = [.inexact]",
         "index .denorm = 6","syndrome false 16 0 = 0x800001"]
IMPORTS = """import ClosureVectorConvert
import ClosureVectorRuntime
open NiuePay.ClosureVectorNumber NiuePay.ClosureVectorRuntime
open NiuePay.ClosureVectorUnpack NiuePay.ClosureVectorConvert NiuePay.ClosureVectorEffects"""
NAMES = ("ConcreteVector","ConcreteVectorBits","ConcreteVectorDecode","IntegratedFloatRounding",
         "ClosureVectorNumber","ClosureVectorUnpack","ClosureVectorRuntime",
         "ClosureVectorEffects","ClosureVectorConvert")


def execute(forms, binaries, *, jobs=3):
    """Compare the two observers against the same native expected snapshots."""
    data = proof.serialized(forms)
    stream = itertools.chain(vector.packets("controls", data), vector.packets("exceptions", data))
    counts, index, raw = {}, [], bytearray()

    def verify(job):
        name, code, expect, lane = job
        words = trial.words(code)
        for binary in binaries:
            observed = trial.invoke(binary, words)
            try:
                trial.compare(expect, observed, code)
            except ValueError as error:
                raise ValueError(f"{name} lane={lane} word={code[-1]:08x} {error}") from error
        return name, words, proof.digest(expect), lane

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while batch := list(itertools.islice(stream, 64)):
            for name, words, pin, lane in pool.map(verify, batch):
                count = counts.setdefault(name, Counter())
                count["programs"] += 1
                count["steps"] += len(words)//4-1
                count["snapshots"] += len(words)//4
                index.append((name, len(raw), len(words), pin, lane))
                raw.extend(words)
    return counts, index, bytes(raw)


def references(concrete,model,spans,files):
    _,native = dims.pinned(concrete/"vector",vector.REPORT)
    _,packed = dims.pinned(concrete/"vector-bits",vector.proof_plan("elements")["pin"])
    _,decoder = dims.pinned(concrete/"vector-decode",vector.proof_plan("decoders")["pin"])
    for key in NAMES[:3]:
        check(decoder[key+".lean"]==files[key].encode(),"changed decoder proof")
    check(packed["ConcreteVectorBits.lean"]==decoder["ConcreteVectorBits.lean"],"changed bits")
    check(native["ConcreteVector.lean"]==decoder["ConcreteVector.lean"],"changed loop")
    target = set(vector.CONVERTERS[:2])
    for row in json.loads(native["arithmetic.json"]):
        if row["target"] in target:
            body = model[spans[row["target"]]]
            check(proof.digest(body)==row["generated"],"wrong caller")
            check(body.count(b"zFPToFixed(")==1,"unexpected primitive")
            target.remove(row["target"])
    check(not target,"missing FPToFixed call")
    index = {}
    for row in json.loads(decoder["decoders.json"]):
        if row["family"] in ("bulk","away"):
            body = model[spans[row["inner"]]]
            check(proof.digest(body)==row["generated"],"different decoder")
            index[row["tag"]] = row["inner"]
    forms = [r for r in json.loads(native["forms.json"]) if not r["to_float"]]
    check({f["tag"] for f in forms}==set(index),"wrong form inventory")
    return forms,index


def executables(a,temp,model,changed,lib,source):
    if a.archive:
        return []
    known,files,first = build.load(a.build)
    check(known==model and files==lib,"wrong repaired build")
    second = policy.verify_folder(a.policy_build,changed,lib)
    binaries = []
    for i,obj in enumerate((first,second)):
        folder = temp/str(i)
        folder.mkdir()
        binary = build.link(folder,a.gmp,source,obj,lib,policy=bool(i))
        check(proof.digest(binary.read_bytes())==trial.LINKS[i],"wrong observer")
        binaries.append(binary)
    return binaries


def source_bindings(inputs, model, spans, changed, alternate, runtime):
    checker = "reconciliation/vector_fixed"
    names = json.loads(proof.run_checker(checker, ["functions"], []))
    return json.loads(proof.run_checker(checker, ["bind"], [
        vector.definitions(model, spans, names),
        vector.definitions(changed, alternate, names),
        runtime, inputs["v8_base"], inputs["prelude"], inputs["stubs"], inputs["impdefs"]]))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("packet","arm","concrete","build","policy-build","gmp","lean-bin"):
        p.add_argument("--"+name,type=Path,required=name in ("packet","arm","concrete"))
    group = p.add_mutually_exclusive_group(required=True)
    group.add_argument("--out",type=Path)
    group.add_argument("--archive",type=Path)
    a = p.parse_args()
    check(all(bool(t)==bool(a.out) for t in (a.build,a.policy_build,a.gmp,a.lean_bin)),
          "provide --build --policy-build --gmp --lean-bin exactly with --out")
    root = a.packet/"inputs/new/arm-v9.4-a"
    pins = dict(abi.source.pin.arm(root,"new")[0]["inputs"])
    inputs = {}
    for name in ("v8_base","prelude","stubs","impdefs"):
        path = "src/"+name+".sail"
        inputs[name] = read(root/path,24<<20,pins[path])
    model,lib,_ = build.inputs(a.packet,a.arm)
    sites,_ = policy.source(a.packet)
    changed,_ = policy.apply(model,policy.select(sites))
    check(proof.digest(changed)==policy.MODEL,"unexpected policy model")
    source = trial.driver(model)
    check(source==trial.driver(changed),"observer changed")
    files = {key:(proof.HERE/(key+".lean")).read_text() for key in NAMES}
    spans = abi.census.index(model)
    forms,index = references(a.concrete,model,spans,files)
    alt = abi.census.index(changed)
    bindings = source_bindings(inputs,model,spans,changed,alt,lib["sail.c"])
    check((forms,index)==references(a.concrete,changed,alt,files),"policy changed caller")
    with TemporaryDirectory() as tmp:
        executables_here = executables(a,Path(tmp).resolve(),model,changed,lib,source)
        counts,traces,raw = execute(forms,executables_here)
    totals = {k:sum(row[k] for row in counts.values()) for k in ("steps","programs","snapshots")}
    print("FPToFixed",len(index),"sites",len(forms),"forms per build",totals,flush=True)
    report = dict(models=[build.REPORT,policy.REPORT],links=trial.LINKS,
                  parents=[vector.REPORT,vector.proof_plan("elements")["pin"],vector.proof_plan("decoders")["pin"],trial.REPORT],
                  totals=totals,counts=counts,sites=len(index),legal=len(forms),mutations=len(bindings["controls"]),
                  oracle=trial.recorded_oracles()["closure_vector_trials"])
    tables = dict(primitives=bindings,sites=index,traces=traces)
    blobs = {"programs.bin":raw,"driver.c":source}
    proof.seal(a,REPORT,files,tables,report,IMPORTS,FALSE,blobs)


if __name__=="__main__":
    main()
