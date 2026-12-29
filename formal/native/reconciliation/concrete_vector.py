"""Run or replay the A64 AdvSIMD and scalar FP whole-object comparisons."""
import argparse
import json
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from dataclasses import asdict
import itertools
from pathlib import Path
import struct
import subprocess
from tempfile import TemporaryDirectory

import concrete_vector_extra as extra
import dispatch_c
import dispatch_audit as audit
import integrated_build as build
import integrated_float_trials as trial
import integrated_policy as policy
import operand_proofs as proof
import execution_dimensions as dims
from execution_dimensions import abi, check, read

REPORT = "db3ff2e7677878822d6232c110ac02334bb62774314a990b1aaf9bbaa703627c"
HOST = "5e4f38a514226d44ab9dd1f4d4e47feff5cf91936937e5fd45c787634a3f3888"
DATA = "cc311c07512543acd35215184b3cc42b02972449dab3e51cd27b4e4d29c24f92"


GROUP = "A64_DataProcFPSIMD"
VECTOR = "zexecute_aarch64_instrs_vector_"
CONVERTERS = tuple(VECTOR+"arithmetic_unary_fp16_conv_"+s for s in
                   ("float_bulk_sisd","float_tieaway_sisd","int_sisd"))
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


SIMD = "reconciliation/simd_trials"
HOST_ROW = struct.Struct("<16Q")
FRAME = struct.Struct("<15Q")
REQUEST = struct.Struct("<17Q")
KINDS = ("paired", "merge", "half1", "half4", "half8", "controls",
         "nan", "infinity", "inexact", "denormal", "invalid", "disabled")


def conversion_forms(words):
    selected = [[word, row["tag"], row["k"], row["inner"], row["execute"]]
                for word, row in words.items()]
    rows, rejected = json.loads(proof.run_checker(SIMD, ["forms"], [proof.serialized(selected)]))
    return {row["word"]: row for row in rows}, rejected


def observer(words):
    folder = proof.HERE / "simd_trials"
    data = struct.pack(f"<{len(words)}I", *words)
    files = [data, (folder / "observer.s.in").read_bytes(), (folder / "observer.c.in").read_bytes()]
    assembly, host = proof.run_checker(SIMD, ["observer"], files).split(b"\0")
    return assembly, host


def packets(mode, data, *options):
    """Unpack bounded pages of trial instructions and expected machine states."""
    cursor = 0
    while True:
        page = proof.run_checker(SIMD, [mode], [data], trailing=[str(cursor), *options])
        after, = struct.unpack_from("<I", page)
        start = 4
        while start < len(page):
            kind, lane, size = struct.unpack_from("<BBI", page, start)
            body = start + 6
            split = body + 4*size
            end = split + trial.STATE.size*(size+1)
            check(size <= 512 and end <= len(page) and kind < len(KINDS), "malformed vector trial")
            code = list(struct.unpack_from(f"<{size}I", page, body))
            yield KINDS[kind], code, page[split:end], None if lane == 255 else lane
            start = end
        if not after:
            break
        check(after > cursor, "vector trial cursor stalled")
        cursor = after


def compare_host(words,raw,forms,rejected):
    check(proof.digest(raw)==DATA,"unexpected hardware result")
    seen = iter(HOST_ROW.iter_unpack(raw))
    valid,illegal,paths = {},{},[]
    choices = proof.serialized(list(forms.values()))
    results = iter(FRAME.iter_unpack(proof.run_checker(SIMD, ["answers"], [choices])))
    for frame in FRAME.iter_unpack(proof.run_checker(SIMD, ["seeds"], [])):
        direct = []
        for word,row in words.items():
            fault,*answer = next(seen)
            tag = row["tag"]
            ext = extra.extension(row["k"])
            check(fault in (0,1) and (fault or not ext),"unexpected CPU extension")
            if fault:
                check(tuple(answer)==frame,"SIGILL changed output")
            accepted = not fault or ext is not None
            if word in forms or word in rejected:
                check(accepted==(word in forms),"conversion admission")
                if accepted:
                    check(tuple(answer)==next(results),"lane arithmetic disagreement")
            if accepted:
                check(word not in illegal,"state-dependent failure")
                valid[word] = tag
            else:
                check(word not in valid,"state-dependent admission")
                illegal[word] = tag
            if not fault:
                direct.append((word,tag,answer))
            elif ext and ext!="bf16":
                indexed = "_element_" in row["execute"]
                value = extra.predict(row["k"],word,indexed,frame)
                direct.append((word,tag,value))
        paths.append((frame,direct))
    check(next(results,None) is None and next(seen,None) is None and len(valid)==2341 and len(illegal)==1079,"hardware count")
    for frame,values,converting in extra.bfloat_cases():
        req = []
        for word,row in words.items():
            op = row["k"]
            if extra.extension(op)=="bf16" and op.startswith("bfcvt")==converting:
                result = extra.bf(op,word,values,"_element_" in row["execute"])
                req.append((word,row["tag"],extra.result(frame,result)))
        paths.append((frame,req))
    check({w for _,requests in paths for w,_,_ in requests}==set(valid),"untested model forms")
    return valid,illegal,paths


def cover(words,bindings,valid):
    data = [proof.serialized(bindings), proof.serialized(list(valid.items()))]
    return tuple(json.loads(proof.run_checker(PACKAGE, ["coverage"], data, trailing=[str(len(words))])))


def programs(valid,invalid,paths,forms):
    for frame, requests in paths:
        if requests:
            raw = bytearray(FRAME.pack(*frame))
            for word, tag, result in requests:
                raw.extend(REQUEST.pack(word, tag, *result))
            for name, code, data, _ in packets("groups", raw):
                yield name, code, data
    choices = proof.serialized(list(forms.values()))
    for name, code, data, _ in packets("merge", choices):
        yield name, code, data
    traps = bytearray(struct.pack("<Q", len(invalid)))
    for table in (invalid, valid):
        for word, tag in table.items():
            traps.extend(struct.pack("<QQ", word, tag))
    for name, code, data, _ in packets("traps", traps):
        yield name, code, data
    for lanes in ("1", "4", "8"):
        for name, code, data, _ in packets("sweep", choices, lanes):
            yield name, code, data


def collect(valid,invalid,paths,forms,binaries=(),scheduler=map):
    stream = programs(valid,invalid,paths,forms)
    counters,index,inputs = {},[],bytearray()
    def verify(job):
        name,code,data = job
        raw = trial.words(code)
        for binary in binaries:
            observed = trial.invoke(binary,raw)
            trial.compare(data,observed,code)
            data = observed
        return name,raw,proof.digest(data)
    while batch:=list(itertools.islice(stream,64)):
        for name,raw,result in scheduler(verify,batch):
            counts = counters.setdefault(name,Counter())
            counts["programs"] += 1
            counts["instructions"] += len(raw)//4-1
            counts["observations"] += len(raw)//4
            index.append((name,len(inputs),len(raw),result))
            inputs.extend(raw)
        if len(index)%1024==0:
            print("Vector programs",len(index),flush=True)
    return counters,index,bytes(inputs)


def observe(folder, source_c, assembly, inputs):
    (folder / "native.c").write_bytes(source_c)
    (folder / "cases.s").write_bytes(assembly)
    subprocess.run(["/usr/bin/clang", "-O0", "-Wl,-reproducible", "native.c", "cases.s", "-o", "native"],
                   check=True, cwd=folder)
    exe = folder.resolve() / "native"
    run = subprocess.run([exe], cwd=folder, input=inputs, capture_output=True, timeout=120)
    check(not run.returncode and not run.stderr, f"hardware comparison {run.returncode} {run.stderr[:200]!r}")
    return run.stdout, proof.digest(exe.read_bytes())


def execute(a,model,lib,changed,source,words,asm,c):
    if a.archive:
        return read(a.archive/"hardware.bin",2<<20,DATA),[]
    fresh,files,obj = build.load(a.build)
    check(fresh==model and files==lib,"unexpected combined build")
    second = policy.verify_folder(a.policy_build,changed,lib)
    folder = a.temp/"host"
    folder.mkdir()
    inputs = proof.run_checker(SIMD, ["seeds"], [])
    raw,pin = observe(folder,c,asm,inputs)
    check(pin==HOST,"wrong hardware observer")
    binaries = []
    for i,object_file in enumerate((obj,second)):
        folder = a.temp/str(i)
        folder.mkdir()
        exe = build.link(folder,a.gmp,source,object_file,lib,policy=bool(i))
        check(proof.digest(exe.read_bytes())==trial.LINKS[i],"different vector observer")
        binaries.append(exe)
    return raw,binaries


FALSE = ["start 4 true (fun _ => 3#16) 7 = 3#16",
         "start 1 true (fun _ => 3#16) 7 = 0#16",
         "put (fun _ => 0#8) 2 5 2 = 0#8",
         "put (fun _ => 0#8) 2 5 3 = 5#8",
         "(128:Nat)/16 = 7","(128:Nat)/32 = 8","(8:Int)-1 = 8",
         "(1504:Nat)%1024 ≠ 480","(5:Nat)%4 ≠ 1","(61:Nat)%4 ≠ 1"]


ELEMENT_CHECKS = "reconciliation/vector_elements"


def proof_plan(mode):
    return json.loads(proof.run_checker(ELEMENT_CHECKS, ["plan", mode], []))


def vector_proof(a, model, lib, changed, words, bindings, forms, rejected):
    # The Makoto plan owns all pins, source names, templates and controls.
    # Reuse the authenticated packet readers and the independent Lean replay.
    plan = proof_plan("decoders" if a.bits else "elements")
    metadata = dict(bindings=bindings, tags={str(w):r["tag"] for w,r in words.items()},
                    forms=list(forms.values()), rejected=rejected,
                    policy=proof.digest(changed),
                    files={name:(proof.HERE/(name+".lean")).read_text() for name in plan["modules"]})
    for name, pin in plan["parents"].items():
        _, files = dims.pinned(getattr(a, name), pin)
        metadata[name] = {key:files[key].decode() for key in plan["read"][name]}
    if plan["loops"]:
        metadata["roles"] = bind(a.packet, model, bindings)
        metadata["policy_roles"] = bind(a.packet, changed, bindings)
    names = set(plan["functions"]) | {r["inner"] for r in bindings if r["execute"] in plan["targets"]}
    root = a.packet/"inputs/new/arm-v9.4-a"
    pins = dict(abi.source.pin.arm(root, "new")[0]["inputs"])
    sources = [read(root/"src"/key, 16<<20, pins["src/"+key]) for key in plan["sources"]]
    templates = [(proof.HERE/"vector_elements"/key).read_bytes() for key in plan["templates"]]
    requests = [proof.serialized(metadata)]
    for code in (model, changed):
        requests.append(definitions(code, abi.census.index(code), names))
    mode = "decoder-proof" if a.bits else "packed-proof"
    result = json.loads(proof.run_checker(ELEMENT_CHECKS, [mode], [
        *requests, lib["sail.c"], *templates, *sources]))
    proof.seal(a, plan["pin"], result["files"], result["tables"], plan["report"],
               plan["imports"], plan["negative"])


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("packet","arm","build","policy-build","gmp","lean-bin"):
        p.add_argument("--"+name,type=Path,required=name in ("packet","arm"))
    p.add_argument("--vector",type=Path,help="check the packed-register proof against this vector packet")
    p.add_argument("--bits",type=Path,help="also use this packed-register packet to check the decoder proof")
    group = p.add_mutually_exclusive_group(required=True)
    group.add_argument("--out",type=Path)
    group.add_argument("--archive",type=Path)
    a = p.parse_args()
    if a.bits and not a.vector:
        p.error("--bits requires --vector")
    if a.vector and (a.build or a.policy_build or a.gmp):
        p.error("--vector uses the existing model inputs")
    check(bool(a.lean_bin)==bool(a.out),"use --lean-bin with --out")
    check(a.vector is not None or all(bool(v)==bool(a.out) for v in (a.build,a.policy_build,a.lean_bin,a.gmp)),
          "use --build --policy-build --lean-bin --gmp with --out")
    model,lib,_ = build.inputs(a.packet,a.arm)
    sites,_ = policy.source(a.packet)
    changed,_ = policy.apply(model,policy.select(sites))
    check(proof.digest(changed)==policy.MODEL,"different constrained selection")
    words,bindings = selected(a.packet,a.arm,model)
    forms,rejected = conversion_forms(words)
    if a.vector:
        return vector_proof(a,model,lib,changed,words,bindings,forms,rejected)
    source = trial.driver(model)
    check(source==trial.driver(changed),"different observer ABI")
    roles = bind(a.packet,model,bindings)
    asm,c = observer(words)
    with TemporaryDirectory() as tmp:
        a.temp = Path(tmp).resolve()
        raw,binaries = execute(a,model,lib,changed,source,words,asm,c)
        valid,invalid,paths = compare_host(words,raw,forms,rejected)
        targets,coverage = cover(words,bindings,valid)
        print("Coverage",coverage,flush=True)
        with ThreadPoolExecutor(max_workers=3) as pool:
            counters,index,inputs = collect(valid,invalid,paths,forms,binaries,pool.map if binaries else map)
    total = {key:sum(row[key] for row in counters.values()) for key in ("programs","instructions","observations")}
    print("Totals per build",total,flush=True)
    recorded = trial.recorded_oracles()
    report = dict(combined=build.REPORT,policy=policy.REPORT,formals=abi.REPORT,observer=trial.REPORT,
                  objects=[build.OBJECT,policy.OBJECT],links=trial.LINKS,hardware=HOST,counts=counters,
                  coverage=coverage,total=total,
                  oracles={name:recorded[name] for name in
                           ("concrete_vector_convert","concrete_vector_extra","integrated_float_reference")})
    selectors = [(w,r["tag"],w in valid,extra.extension(r["k"])) for w,r in words.items()]
    tables = dict(targets=targets,bindings=bindings,selectors=selectors,arithmetic=roles,
                  forms=list(forms.values()),traces=index)
    blobs = {"hardware.bin":raw,"hardware.c":c,"cases.s":asm,"driver.c":source,"programs.bin":inputs}
    module = "ConcreteVector"
    files = {module:(proof.HERE/(module+".lean")).read_text()}
    imports = "import "+module+"\nopen NiuePay.ConcreteVector"
    proof.seal(a,REPORT,files,tables,report,imports,FALSE,blobs)


if __name__=="__main__":
    main()
