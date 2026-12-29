"""Run or replay the A64 AdvSIMD and scalar FP whole-object comparisons."""
import argparse
import json
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from dataclasses import asdict
import itertools
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import concrete_vector_cases as cases
import concrete_vector_convert as conversion
import concrete_vector_extra as extra
import concrete_vector_select as select
import integrated_build as build
import integrated_float_trials as trial
import integrated_policy as policy
import operand_proofs as proof
from open_operands import abi,check,dims,read

REPORT = "db3ff2e7677878822d6232c110ac02334bb62774314a990b1aaf9bbaa703627c"
HOST = "5e4f38a514226d44ab9dd1f4d4e47feff5cf91936937e5fd45c787634a3f3888"
DATA = "cc311c07512543acd35215184b3cc42b02972449dab3e51cd27b4e4d29c24f92"


def compare_host(words,raw,forms,rejected):
    check(proof.digest(raw)==DATA,"unexpected hardware result")
    seen = iter(cases.HOST.iter_unpack(raw))
    valid,illegal,paths = {},{},[]
    for frame in cases.seeds():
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
                    check(tuple(answer)==conversion.answer(forms[word],frame),"lane arithmetic disagreement")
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
    check(next(seen,None) is None and len(valid)==2341 and len(illegal)==1079,"hardware count")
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
    active = set(valid.values())
    check(active=={row["tag"] for row in bindings}-select.SHADOW,"absent handler")
    inserts = set()
    for w in valid:
        if words[w]["execute"]==select.VECTOR+"transfer_vector_insert":
            imm5 = (w>>16)&31
            inserts.add(((imm5&-imm5)*8,128 if w>>14&1 else 64))
    check(inserts==set(itertools.product((8,16,32,64),(64,128))),"insert call arms")
    targets = sorted({r["execute"] for r in bindings if r["tag"] in active})
    check(targets==sorted({r["execute"] for r in bindings}),"empty target")
    extra_words = Counter(extra.extension(words[w]["k"]) or "native" for w in valid)
    report = dict(targets=len(targets),extensions=extra_words,decoders=len(bindings),
                  reached_decoders=len(active),selectors=len(words),accepted=len(valid))
    for key in ("calls","positions"):
        report[key] = sum(row[key] for row in bindings)
        report["reached_"+key] = sum(row[key] for row in bindings if row["tag"] in active)
    return targets,report


def programs(valid,invalid,paths,forms):
    for frame,requests in paths:
        for code,data in cases.groups(frame,requests):
            yield "paired",code,data
    yield from conversion.samples(forms)
    for word,tag in invalid.items():
        yield cases.trap(word,tag,False)
    trapped = set()
    for word,tag in valid.items():
        if tag not in trapped:
            yield cases.trap(word,tag,True)
            trapped.add(tag)
    for spec in conversion.sweep(forms):
        yield conversion.half_program(spec)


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
    inputs = b"".join(cases.FRAME.pack(*state) for state in cases.seeds())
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
                    forms=[asdict(f) for f in forms.values()], rejected=rejected,
                    policy=proof.digest(changed),
                    files={name:(proof.HERE/(name+".lean")).read_text() for name in plan["modules"]})
    for name, pin in plan["parents"].items():
        _, files = dims.pinned(getattr(a, name), pin)
        metadata[name] = {key:files[key].decode() for key in plan["read"][name]}
    if plan["loops"]:
        metadata["roles"] = select.bind(a.packet, model, bindings)
        metadata["policy_roles"] = select.bind(a.packet, changed, bindings)
    names = set(plan["functions"]) | {r["inner"] for r in bindings if r["execute"] in plan["targets"]}
    root = a.packet/"inputs/new/arm-v9.4-a"
    pins = dict(abi.source.pin.arm(root, "new")[0]["inputs"])
    sources = [read(root/"src"/key, 16<<20, pins["src/"+key]) for key in plan["sources"]]
    templates = [(proof.HERE/"vector_elements"/key).read_bytes() for key in plan["templates"]]
    requests = [proof.serialized(metadata)]
    for code in (model, changed):
        requests.append(select.definitions(code, abi.census.index(code), names))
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
    words,bindings = select.selected(a.packet,a.arm,model)
    forms,rejected = conversion.forms(words)
    if a.vector:
        return vector_proof(a,model,lib,changed,words,bindings,forms,rejected)
    source = trial.driver(model)
    check(source==trial.driver(changed),"different observer ABI")
    roles = select.bind(a.packet,model,bindings)
    asm,c = cases.source(words)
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
    report = dict(combined=build.REPORT,policy=policy.REPORT,formals=abi.REPORT,observer=trial.REPORT,
                  objects=[build.OBJECT,policy.OBJECT],links=trial.LINKS,hardware=HOST,counts=counters,
                  coverage=coverage,total=total,
                  oracles={name:proof.digest((proof.HERE/(name+".py")).read_bytes()) for name in
                           ("concrete_vector_convert","concrete_vector_extra","integrated_float_reference")})
    selectors = [(w,r["tag"],w in valid,extra.extension(r["k"])) for w,r in words.items()]
    tables = dict(targets=targets,bindings=bindings,selectors=selectors,arithmetic=roles,
                  forms=[asdict(f) for f in forms.values()],traces=index)
    blobs = {"hardware.bin":raw,"hardware.c":c,"cases.s":asm,"driver.c":source,"programs.bin":inputs}
    module = "ConcreteVector"
    files = {module:(proof.HERE/(module+".lean")).read_text()}
    imports = "import "+module+"\nopen NiuePay.ConcreteVector"
    proof.seal(a,REPORT,files,tables,report,imports,FALSE,blobs)


if __name__=="__main__":
    main()
