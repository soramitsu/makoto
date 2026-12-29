#!/usr/bin/env python3
"""Rebuild and replay complete Arm instruction dispatch against the Sail 0.19 packet."""
import argparse
from dataclasses import asdict,replace
from hashlib import sha256
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import dispatch_c
from dispatch_c import read_source
import sail_preflight
import top_control
import top_correction

HERE = Path(__file__).resolve().parent
check, pin = dispatch_c.check, dispatch_c.pin
MODEL = "ab457ba8338739e152a52cc057c2b1f256776736fba93196a8bc6d40ac839748"
REPORT = "a167b4995bd866a06ffaf3565e002a376090b84dd0f39b94160a980b3d7521f0"
VARIANT = "a4f86c4182cbf9f25dea2db3366d624ce68f0f59cc694ff5f5c266b652ac6cfc"
LINKED = "e89e25ba6c81f84e4509a2e2fe9e7295ee0e148b0b9c93cc21f882edb8a9b74a"
BINDINGS = "a16ab37549ca19a900dddfbcbe506eaa23628e65785da0fbba5cc0199183498b"
FORMALS = "abd527e3a207b3ec5f12d48bada309f4259748971247875646b60fc309156c7d"
LIBRARY = ("SailFields", "Dispatch", "DispatchExceptions", "TopControl", "TopPaths", "DispatchLink",
           "TopRepair", "TopDepth", "DispatchRepaired")


def digest(data):
    return sha256(data).hexdigest()


def invoke(package, mode, *items):
    # Group order affects the Lean imports, C definitions and trial order.
    from operand_proofs import run_checker
    inputs = [v if isinstance(v, bytes) else
              json.dumps(v,default=asdict,separators=(",",":")).encode() for v in items]
    return run_checker("reconciliation/"+package,mode,inputs)


def native(mode,*items):
    return invoke("dispatch_tables",mode,*items)


def trial(mode,*items):
    return invoke("dispatch_trials",[mode],*items)


def harness(model,regions,tables):
    return trial("harness",tables,model,b"\n".join(regions.values()))


def probe_streams(src,checked):
    request,response,report = trial("expected",src,sorted(checked)).split(b"\0")
    return request,response,json.loads(report)


def run_probe(packet,work,gmp,model,src,gen):
    lib = sail_preflight.stage_library(packet/"inputs/releases/sail-0.19.tbz",work/"lib")
    trial("runtime",lib["library"])
    data = harness(model,gen[4],src[0])
    (work/"dispatch.c").write_bytes(data)
    command = ["clang", "-std=gnu11", "-O0", "-I", str(gmp/"include"), "-Ilib",
               "dispatch.c", "lib/sail.c", "-L", str(gmp/"lib"), "-lgmp", "-o", "probe"]
    subprocess.run(command,cwd=work,check=True)
    request,want,report = probe_streams(src,gen[3])
    got = subprocess.check_output([work/"probe"],input=request,cwd=work)
    trial("check",want,got)
    return {**report,"harness":digest(data),"requests":digest(request),"responses":digest(got)}


def paired(mode,src,gen):
    a,b,c,checked,_ = gen
    return json.loads(native([mode],src,(a,b,c,len(checked))))


def converted(rows):
    fields = iter(json.loads(native(["convert"],[f for r in rows for f in (r.need,r.avoid,r.fields)])))
    def take():
        return list(map(tuple,next(fields)))
    return [replace(r,need=take(),avoid=take(),fields=take()) for r in rows]


def converted_routes(rows):
    fields = json.loads(native(["convert"],[f for f,_ in rows]))
    return [(list(map(tuple,f)),t) for f,(_,t) in zip(fields,rows,strict=True)]


def classify(tables):
    return json.loads(native(["classify"],tables))


def classification(tables):
    return native(["classification"],tables).decode()


def handlers(tables,functions,bindings):
    return native(["handlers"],tables,functions.encode(),bindings).decode()


def mutations(src,gen,root):
    tables,misses,routes,checked,regions = gen
    passed = []
    source = (root/"src/instrs64.sail").read_bytes()
    for step,(name,label,_,_) in enumerate(json.loads(native(["controls"]))):
        data = source if name=="source" else regions[name]
        changed = native(["mutate",str(step)],data)
        try:
            if name=="source":
                dispatch_c.sail(["clause","instrs64.sail"],[changed])
            else:
                rows,miss = dispatch_c.Reader(name,changed).read()
                if name in tables:
                    altered = ({**tables,name:rows},{**misses,name:miss},routes,checked,regions)
                else:
                    altered = (tables,misses,{**routes,name:rows},checked,regions)
                paired("compare",src,altered)
        except (ValueError,KeyError):
            passed.append(label)
        else:
            raise ValueError("accepted control "+label)
    return passed


def extract(packet):
    root = packet/"inputs/new/arm-v9.4-a"
    path = packet/"toolchain/arm-v9.4-a/armv9.c"
    model = pin.read(path, 512 << 20, MODEL)
    src = read_source(root)
    gen = dispatch_c.read(model)
    stats = paired("compare",src, gen)
    controls = mutations(src, gen, root)
    files = paired("modules",src, gen)
    files["DispatchClassification"] = classification(src[0])
    s,c,_ = top_control.inputs(root, path)
    programs,_ = top_control.lower_all(s,c)
    files["TopWrappers"],_ = top_control.module(programs)
    spans = top_control.c_index(model)
    key = "z"+top_correction.NAME
    derived, patch = top_correction.emission(model,spans[key])
    fixed = {}
    for name in top_control.PROCS:
        code = top_correction.replace(c[name]) if name == top_correction.NAME else c[name]
        fixed[name],_ = top_control.lower(name,code,True)
        check(fixed[name] == top_correction.exposed(programs[0][name]), "wrong correction")
    files["TopCorrected"],_ = top_correction.proof(fixed,top_control.Trees,top_control.PROCS)
    for name in LIBRARY:
        files[name] = pin.read(HERE/(name+".lean"), 1 << 20).decode()
    check(len(files) == 78, "unexpected module count")
    result = dict(model=MODEL, corrected=digest(derived), patch=digest(patch.encode()),
                  inputs=pin.ARM["new"][2], dispatch=stats, controls=controls,
                  modules={k:digest(v.encode()) for k,v in files.items()})
    return model, src, gen, files, result


def lean_module(name,work,lean,env):
    # leanchecker invokes lean by name. Use the same toolchain that
    # emitted this module even when another launcher precedes it.
    lean = lean.resolve()
    env = dict(env, PATH=str(lean) + os.pathsep + env.get("PATH", os.defpath))
    def run(cmd):
        cp = subprocess.run(cmd,cwd=work,env=env,stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT,text=True)
        if cp.returncode or "sorryAx" in cp.stdout or "ofReduceBool" in cp.stdout:
            raise ValueError(f"failed {name}\n{cp.stdout[-3000:]}")
        return cp.stdout
    raw = run([lean/"lean","-j1","-s131072","-DwarningAsError=true","-o",name+".olean",name+".lean"])
    return raw,run([lean/"leanchecker",name])


def replay(files, work, lean, jobs):
    from operand_proofs import run_checker
    work.mkdir()
    data = json.dumps(files,separators=(",",":")).encode()
    plan = run_checker("reconciliation/kernel_bundle",["dispatch"],[data],trailing=[work])
    waves = {}
    for row in plan.decode("ascii").splitlines():
        wave, name = row.split()
        waves.setdefault(wave,[]).append(name)
    env = dict(os.environ, LEAN_PATH=str(work), LEAN_NUM_THREADS="1")
    version = subprocess.check_output([lean/"lean","--version"],env=env,text=True)
    check(version.startswith("Lean (version 4.30.0,"), "requires Lean 4.30.0")
    def build(name):
        raw,_ = lean_module(name,work,lean,env)
        return name, raw

    reports = {}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for ready in waves.values():
            for name, log in pool.map(build,ready):
                reports[name] = log
                print(f"{len(reports)}/{len(files)} {name}",flush=True)
    check(reports.keys() == files.keys(),"missing kernel completion")
    return reports


class DecoderSignatures:
    """Packet transport and the parameter interface used by the execution readers."""

    MODEL = "296a03192944291f21b8619ef83c49e3a71a9bd6b17910c5a5c58c46a4d08b76"
    REPORT = "e4f2e9a66c58e9149537eb64bcbfc8e6c2f7131c637b370404637525b71bc5ae"
    FORMALS = FORMALS

    @staticmethod
    def source(files):
        return invoke("dispatch_formals",["source"],list(files),*files.values())

    @staticmethod
    def read_source(files):
        from types import SimpleNamespace
        raw = DecoderSignatures.source({k:v.encode() for k,v in files.items()})
        entries = json.loads(raw)
        check(len(entries)==3939,"uncovered Sail decoder declaration")
        for key,row in entries.items():
            row["args"] = tuple(row["args"])
            row["slices"] = tuple(map(tuple,row["slices"]))
            entries[key] = SimpleNamespace(**row)
        return entries

    # The execution-body readers independently check this naming convention.
    @staticmethod
    def encode(name):
        check(name.isascii() and name.isidentifier(),"illegal source binder")
        return "z"+name.replace("z","zz")

    @staticmethod
    def shape(values):
        return values[0] if len(values)==1 else "("+", ".join(values)+")"

    @classmethod
    def documents(cls, packet, model_path):
        root = packet/"inputs/new/arm-v9.4-a"
        hashes = dict(pin.arm(root,"new")[0]["inputs"])
        files = {k:pin.read(root/k,12<<20,hashes[k]) for k in dispatch_c.INSTRUCTIONS}
        model = pin.read(model_path,512<<20,cls.MODEL)
        original = read_source(root)[0]
        generated,_,_,_,regions = dispatch_c.read(model)
        sail = cls.source(files)
        c = invoke("dispatch_formals",["target"],model,generated,*(regions[k] for k in generated))
        inputs = dict(model=cls.MODEL,instructions={k:hashes[k] for k in files})
        raw = invoke("dispatch_formals",["documents"],original,generated,sail,c,inputs)
        return dict(zip(("formals.json","bindings.json","report.json"),raw.split(b"\0"),strict=True))


def signatures(args):
    docs = DecoderSignatures.documents(args.packet,args.model)
    if args.out:
        args.out.mkdir(parents=True,exist_ok=False)
        for name,data in docs.items():
            (args.out/name).write_bytes(data)
    else:
        for name,data in docs.items():
            expected = DecoderSignatures.REPORT if name=="report.json" else None
            check(pin.read(args.archive/name,8<<20,expected)==data,"changed signature audit "+name)
    print("Matched 3,939 decoder entry signatures, 21,597 fields and 33 unit entries. "
          "Rejected 22 mutations.",digest(docs["report.json"]))


def links(mode, *items):
    return json.loads(invoke("dispatch_links",mode,*items))


def verified(files, reports):
    return links(["verified"],files,reports)


def linked_modules(dispatch, wrappers, selection, pending):
    return links(["sources",HERE,dispatch,wrappers,pending],
                 pin.read(dispatch/"report.json",2<<20,REPORT),
                 pin.read(wrappers/"report.json",2<<20,VARIANT),
                 pin.read(selection,2<<20),
                 pin.read(pending/"report.json",1<<20,PENDING))


def binding_inputs(packet, arm, selection, formals):
    compiler = arm/"compiler"
    base = json.loads(pin.read(compiler/"linked/report.json",2<<20,LINKED))
    files, identity = linked_modules(arm/"dispatch",compiler/"variant",selection,compiler/"pending")
    check(base["inputs"] == identity,"different linked proof")
    tables = read_source(packet/"inputs/new/arm-v9.4-a")[0]
    additional = links(["signatures"],tables,pin.read(formals,2<<20,FORMALS),
                       pin.read(HERE/"DispatchBindings.lean",1<<20),
                       pin.read(HERE/"BindingStep.lean",1<<20))
    check(not files.keys() & additional.keys() and len(additional)==47,"wrong additional modules")
    pins = dict(linked=LINKED,formals=FORMALS,
                modules={k:digest(v.encode()) for k,v in additional.items()})
    return files,additional,pins,base


def audit_links(args):
    if args.bindings:
        files, more, identity, base = binding_inputs(args.packet,args.arm,args.selection,args.formals)
        modules = files | more
        expected = BINDINGS
    else:
        files, identity = linked_modules(args.dispatch,args.wrappers,args.selection,args.pending)
        modules = files
        expected = LINKED
    if args.archive:
        archived = json.loads(pin.read(args.archive/"report.json",1<<20 if args.bindings else 2<<20,
                                       expected))
        logs = archived["outputs"]
    else:
        check(args.lean_bin,"supply --lean-bin")
        with TemporaryDirectory(prefix="dispatch-") as tmp:
            logs = replay(modules,Path(tmp).resolve()/"proof",args.lean_bin.resolve(),args.jobs)
        if args.bindings:
            check({k:logs[k] for k in files}==base["outputs"],"different base proof results")
            logs = {k:logs[k] for k in more}
    if args.bindings:
        report = dict(inputs=identity,outputs=logs,claims=links(["bindings"],more,logs))
    else:
        report = dict(inputs=identity,outputs=logs,**links(["linked"],files,logs))
    if args.archive:
        check(archived == report,"changed linked proof evidence")
        print("Matched 47 modules and 52 extra declarations against the linked dispatch. No Lean execution."
              if args.bindings else "Matched 87 sources and 42 additional conclusions. No Lean execution.")
    else:
        raw = (json.dumps(report,indent=2,sort_keys=True)+"\n").encode()
        args.out.mkdir()
        (args.out/"report.json").write_bytes(raw)
        print("Completed 134 modules." if args.bindings else "Cold replay passed.",digest(raw))


RETAIL_OBSERVATIONS = "b416c483c5bf68ddc92130f0b8b872c1e3910c4ab6e10fb72a5a740f481e4096"


def retail_inputs(bundle,packet,dispatch):
    import branch_helpers
    import trajectory
    prior = trajectory.closure(branch_helpers.replay_inputs(bundle)[1],"BodyTrajectory")
    report = json.loads(pin.read(dispatch/"report.json",1<<20,REPORT))
    files = {k:pin.read(dispatch/(k+".lean"),2<<20,h).decode() for k,h in report["modules"].items()}
    support = trajectory.closure(files,"DispatchProgram")
    native(["shared"],prior,support)
    raw = pin.read(packet/"arm64/replay/observations.json",2<<20,RETAIL_OBSERVATIONS)
    bindings = json.loads(raw)["bindings"]["decoder"]
    tables = read_source(packet/"inputs/new/arm-v9.4-a")[0]
    interface = native(["bridge"],tables,prior["BodyFunctions"].encode(),bindings)
    extra = {"DispatchHandlers":interface.decode(),
             "DispatchRetail":pin.read(HERE/"DispatchRetail.lean",1<<20).decode()}
    return prior,support,extra


def warm_retail(parents,extra,lean,work,objects):
    # Already checked objects are an explicit trust input. Equal source
    # bytes alone do not establish the provenance of the supplied objects.
    for deps,folder in zip(parents,objects,strict=True):
        for name,text in deps.items():
            check((folder/(name+".lean")).read_text() == text,"changed dependency "+name)
            obj = (folder/(name+".olean")).resolve(strict=True)
            if not (work/obj.name).exists():
                (work/obj.name).symlink_to(obj)
    env = dict(os.environ,LEAN_PATH=str(work),LEAN_NUM_THREADS="1")
    logs = {}
    for name,source in extra.items():
        (work/(name+".lean")).write_text(source)
        logs[name] = "".join(lean_module(name,work,lean,env))
    return logs


def retail(args):
    import trajectory
    base,support,extra = retail_inputs(args.bundle,args.packet,args.dispatch)
    deps = base | support
    if args.out:
        check(args.lean_bin,"supply --lean-bin")
        lean = args.lean_bin.resolve(strict=True)
        check(subprocess.check_output([lean/"lean","--version"],text=True).startswith(
            "Lean (version 4.30.0,"), "requires Lean 4.30.0")
        with TemporaryDirectory(prefix="retail-decode-") as tmp:
            work = Path(tmp).resolve()
            if args.trusted:
                logs = warm_retail((base,support),extra,lean,work,args.trusted)
            else:
                all_logs = trajectory.replay(deps|extra,work/"lean",lean,args.jobs,stack=262144,progress=None)
                logs = {k:all_logs[k] for k in extra}
        count = len(deps) if args.trusted else 0
    else:
        prior = json.loads(pin.read(args.archive/"report.json",1<<20))
        for key,source in extra.items():
            check(pin.read(args.archive/(key+".lean"),1<<20).decode()==source,"altered "+key)
        logs,count = prior["reports"],prior["trusted"]
    report = json.loads(native(["retail"],deps|extra,logs,count))
    if args.out:
        args.out.mkdir()
        for key,source in extra.items():
            (args.out/(key+".lean")).write_text(source)
        (args.out/"report.json").write_text(json.dumps(report,sort_keys=True,indent=2)+"\n")
        print("Replayed Lean and leanchecker.")
    else:
        check(prior == report,"changed integration data")
        print("Recomputed sources and checked earlier conclusions. No kernel run.")
    print(len(report["sources"]),"modules,",report["trusted"],"trusted parent objects,",
          report["sites"],"sites,",report["steps"],"retired instructions.")


def record(model,src,gen,files,stats,reports,probe):
    check(probe["missing_handlers"] == stats["dispatch"]["forced"] and
          probe["reached"] == dict(call=3913, U=19, C=26) and probe["runs"] == 164361 and
          probe["harness"] == digest(harness(model,gen[4],src[0])), "C probe coverage")
    requests, responses, expected = probe_streams(src,gen[3])
    check(probe == dict(expected, harness=probe["harness"], requests=digest(requests),
                        responses=digest(responses)), "probe cases or outputs changed")
    return {**stats,"audited":verified(files,reports),"reports":reports,"probe":probe}


PENDING = "e5d44c80ef33e94c9c7ca73eb166d5ae7c173b6cf514695f829638f325570743"


def faults(mode, *inputs):
    return invoke("pending_faults", [mode], *inputs)


def fault_cases(packet):
    source = read_source(packet / "inputs/new/arm-v9.4-a")
    request, response, _ = probe_streams(source, set())
    return json.loads(faults("select", request, response))


def fault_models(args, reset):
    # The C sources in an archive are never linked. Derive the patched
    # observer and the original stop site from the two local models.
    original = pin.read(args.packet / "toolchain/arm-v9.4-a/armv9.c", 512 << 20, MODEL)
    anchors = pin.read(HERE / "pending_faults/anchors.json", 1 << 16)
    check(json.loads(anchors)[0] == top_correction.RETHROW, "different rethrow block")
    stopped = faults("mark", original, anchors)
    machine = (HERE / "thumb_machine.c").read_bytes()
    launch = (stopped, reset.abi(original).encode(), machine) if args.out else None
    del original
    model = args.model.read_bytes()
    header, driver = faults("fixed", model, reset.abi(model).encode(), machine).split(b"\0")
    inputs = dict(marked=digest(stopped), runtime=reset.NEW_RUNTIME, model=digest(model), sites=REPORT)
    return launch, inputs, header, driver, machine


def fault_run(args, reset, cases, folder, header, driver, stopped=None):
    folder.mkdir()
    (folder / "thumb_abi.h").write_bytes(header)
    name = "thumb_machine.c" if stopped is not None else "escaped.c"
    (folder / name).write_bytes(driver)
    sail_preflight.stage_library(args.packet / "inputs/releases/sail-0.19.tbz", folder / "lib")
    for filename, expected in reset.NEW_RUNTIME.items():
        (folder / filename).write_bytes(reset.checked(folder / "lib" / filename, expected))
    names = [name, "elf.c", "rts.c", "sail.c", "sail_failure.c", "sail_config.c", "cJSON.c"]
    compiler, gmp = str(args.clang.resolve()), args.gmp.resolve()
    flags = [compiler, "-O0", "-DHAVE_SETCONFIG", "-I", str(gmp / "include")]
    if stopped is not None:
        (folder / "armv9.c").write_bytes(stopped)
        subprocess.run(flags + ["-w", "-Dmain=armv9main", "-c", "armv9.c"], cwd=folder, check=True)
    obj = "armv9.o" if stopped is not None else args.object.resolve()
    subprocess.run(flags + [*names, obj, "-L", str(gmp / "lib"), "-lgmp", "-lz", "-o", "machine"],
                   cwd=folder, check=True)
    traces = {}
    for key, row in cases.items():
        call = subprocess.run([folder / "machine", *map(str, row["ram"])], cwd=folder,
                              capture_output=True, timeout=60)
        status = 86 if stopped is not None else 0
        check(not call.stderr and call.returncode == status, "wrong exception status " + key)
        if stopped is not None:
            print(key, call.returncode, call.stdout.splitlines()[-1][-100:], flush=True)
            traces[key] = dict(row, stdout=call.stdout.decode())
        else:
            traces[key] = call.stdout.decode()
    sha = sail_preflight.file_sha
    program = sha(folder / "machine")
    if stopped is not None:
        version = subprocess.check_output([compiler, "--version"], text=True).splitlines()[0]
        reset.write_json(folder / "traces.json", traces)
        reset.write_json(folder / "build.json", dict(model=digest(stopped), inputs=reset.NEW_RUNTIME,
                         compiler=version, object=sha(folder / "armv9.o"), program=program))
    else:
        reset.write_json(folder / "exits.json", traces)
        reset.write_json(folder / "repaired.json", dict(model=sha(args.model), object=sha(obj),
                         program=program, header=digest(header), driver=digest(driver)))


def reset_faults(args):
    import thumb_reset as reset
    cases = fault_cases(args.packet)
    if args.controls:
        result = faults("challenge", cases, (args.archive / "traces.json").read_bytes(),
                        (args.archive / "exits.json").read_bytes(), (args.reference / "original.json").read_bytes())
        print(result.decode(), end="")
        return
    launch, inputs, header, driver, machine = fault_models(args, reset)
    before = after = args.archive
    if args.out:
        work = args.work.resolve()
        work.mkdir()
        before, after = work / "stopped", work / "escaped"
        stopped, base, observer = launch
        fault_run(args, reset, cases, before, base, observer, stopped)
        fault_run(args, reset, cases, after, header, driver)
    files = {path.name: path.read_bytes() for path in
             (before / "traces.json", before / "build.json", after / "exits.json", after / "repaired.json")}
    baseline = pin.read(args.reference / "original.json", 1 << 20, reset.TRACE_PINS["original"])
    report, body = faults("qualify", cases, files["traces.json"], files["exits.json"], baseline,
                          files["build.json"], files["repaired.json"], args.build.read_bytes(), inputs,
                          header, driver, (HERE / "DispatchPending.lean").read_bytes(), machine).split(b"\0")
    result = json.loads(report)
    if args.archive:
        old = pin.read(args.archive / "report.json", 1 << 20, PENDING)
        check(json.loads(old) == result and (args.archive / "PendingCases.lean").read_bytes() == body,
              "wrong pending report")
        print("Matched 23 reset paths through unmatched exceptions. No program execution.")
    else:
        args.out.mkdir()
        for name, data in files.items():
            (args.out / name).write_bytes(data)
        (args.out / "PendingCases.lean").write_bytes(body)
        reset.write_json(args.out / "report.json", result)
        print(result["encodings"], result["tags"], sail_preflight.file_sha(args.out / "report.json"))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--retail",action="store_true",help="link the projected retail trajectory")
    mode.add_argument("--signatures",action="store_true",help="audit Sail and C decoder signatures")
    mode.add_argument("--linked",action="store_true",help="link wrapper and pending proof inputs")
    mode.add_argument("--bindings",action="store_true",help="audit formal arguments for the linked proof")
    mode.add_argument("--reset-faults",action="store_true",help="replay the unmatched instruction catch")
    p.add_argument("--controls",action="store_true",help="check the archived reset fault mutations")
    for field in ("reference", "build", "work", "clang", "object"):
        p.add_argument("--"+field,type=Path)
    p.add_argument("original",type=Path,nargs="?")
    for name in ("packet","bundle","arm","model","formals","selection","dispatch","wrappers","pending"):
        p.add_argument("--"+name,type=Path)
    p.add_argument("--trusted",nargs=2,type=Path,metavar=("PRIOR","DISPATCH"))
    p.add_argument("--lean-bin",type=Path)
    p.add_argument("--gmp",type=Path)
    p.add_argument("--jobs",type=int,default=2)
    dest = p.add_mutually_exclusive_group(required=True)
    dest.add_argument("--out",type=Path, help="fresh proof and native run, in a new folder")
    dest.add_argument("--archive",type=Path, help="re-extract inputs and validate earlier data only")
    args = p.parse_args()
    if args.reset_faults:
        if args.original or not args.packet or not args.reference:
            p.error("supply --packet and --reference for --reset-faults")
        if args.controls and not args.archive:
            p.error("--controls requires --archive")
        if not args.controls and not (args.model and args.build):
            p.error("supply --model and --build for reset faults")
        if args.out and not (args.work and args.gmp and args.clang and args.object):
            p.error("supply work, GMP, Clang and Arm object")
        return reset_faults(args)
    if args.controls or args.reference or args.work or args.clang or args.object or args.build:
        p.error("these options require --reset-faults")
    if args.retail:
        if args.original or not args.bundle or not args.packet or not args.dispatch:
            p.error("supply --bundle --packet and --dispatch")
        return retail(args)
    if args.trusted:
        p.error("--trusted is available only with --retail")
    if args.signatures:
        if args.original or not args.packet or not args.model:
            p.error("supply --packet and --model")
        return signatures(args)
    if args.linked or args.bindings:
        names = ("packet","arm","formals","selection") if args.bindings else (
            "dispatch","wrappers","pending","selection")
        if args.original or not all(getattr(args,k) for k in names):
            p.error("supply "+" ".join("--"+k for k in names))
        if args.jobs not in range(1,6 if args.bindings else 5):
            p.error("invalid number of Lean workers")
        return audit_links(args)
    if not args.original or args.packet:
        p.error("supply the dispatch packet")
    args.packet = args.original
    model,src,gen,files,stats = extract(args.packet)
    if args.out:
        check(args.lean_bin and args.gmp and args.jobs > 0, "supply --lean-bin and --gmp")
        with TemporaryDirectory(prefix="dispatch-") as tmp:
            work = Path(tmp).resolve()
            probe = run_probe(args.packet,work,args.gmp.resolve(),model,src,gen)
            reports = replay(files,work/"proof",args.lean_bin.resolve(),args.jobs)
        result = record(model,src,gen,files,stats,reports,probe)
        args.out.mkdir()
        for name,text in files.items():
            (args.out/(name+".lean")).write_text(text)
        (args.out/"report.json").write_text(json.dumps(result,sort_keys=True,indent=2)+"\n")
        print("Fresh Lean, leanchecker and native replay passed.")
    else:
        old = json.loads(pin.read(args.archive/"report.json",1 << 20,REPORT))
        for name,text in files.items():
            check(pin.read(args.archive/(name+".lean"),2 << 20) == text.encode(), "different input "+name)
        result = record(model,src,gen,files,stats,old["reports"],old["probe"])
        check(old == result, "different proof inventory")
        print("Prior report and inputs matched. No compilers invoked.")
    print(len(files),"modules,",result["audited"],"audited results,",result["probe"]["runs"],"native cases")


if __name__ == "__main__":
    main()
