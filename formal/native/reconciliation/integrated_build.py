"""Materialize, compile and verify the combined Armv9.4-A and Sail 0.19 repairs."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

import terminal_boot as shifts
from operand_proofs import abi, check, read, digest, serialized, publish, run_checker

MODEL = "a743e9631c37fe596d7ae91a8286aed38433edb5f9603cbe152d11b3e481da09"
OBJECT = "23ad1b4765a49d5b81f92d68b976d64802c6f287a47313f127054f5d17f7f3b9"
RUNTIME = shifts.reset.NEW_RUNTIME | {"sail.c":shifts.SHIFT_FIXED}
MAIN = b"""extern int armv9main(int, char **);
int main(int argc, char **argv) { return armv9main(argc, argv); }
"""
SOURCES = ["elf.c","rts.c","sail.c","sail_failure.c","sail_config.c","cJSON.c"]


A32_PLAN = Path(__file__).with_name("a32_bindings").joinpath("bindings.json").read_bytes()
A32 = json.loads(A32_PLAN)


def a32_bind(mode,data,*inputs):
    return json.loads(run_checker("reconciliation/a32_bindings",[mode],[A32_PLAN,serialized(data),*inputs]))


def a32_reader(mode,*data):
    return run_checker("reconciliation/a32_reader",[mode],data)


def a32_helpers(files,model,spans):
    text = "\n".join((files["src/builtins.sail"],files["src/v8_base.sail"]))
    sail = json.loads(a32_reader("sources",text.encode(),files["src/prelude.sail"].encode()))
    return sail,{k:model[spans["z"+k]].decode() for k in [*sail,"__id"]}


def a32_arithmetic(sail,c):
    import operand_proofs as proof
    args,code = proof.helper_sail("AddWithCarry",sail["AddWithCarry"],":flat-s")
    data = [sail["IsZero"],sail["IsZeroBit"],args,code]
    data.extend(proof.helper_c("z"+k,c[k]) for k in ("IsZero","IsZeroBit","AddWithCarry"))
    return proof.freeze(json.loads(a32_reader("arithmetic",serialized(data))))


def a32_trial(mode,*inputs):
    return run_checker("reconciliation/a32_trials",[mode],inputs)


def a32_driver(model,rows):
    templates = Path(__file__).with_name("a32_trials")
    return a32_trial("harness",serialized(rows),model,shifts.reset.abi(model).encode(),
                     (templates/"Headers.c.in").read_bytes(),(templates/"Main.c.in").read_bytes())


def a32_cases(rows,mode):
    # Only the request portion goes to the linked program.
    header,body = a32_trial(mode,serialized(rows)).split(b"\n",1)
    counts,details = json.loads(header)
    size = 108*len(details)
    check(size<len(body),"incomplete A32 request or answer stream")
    return body[:size],body[size:],counts,details


CHOICE_TRIALS = Path(__file__).with_name("choice_trials")
CHOICE_PLAN = (CHOICE_TRIALS/"choices.json").read_bytes()
MOPS = json.loads(CHOICE_PLAN)


def choice_reader(mode,doc,*extra):
    return run_checker("reconciliation/choice_trials",[mode],[CHOICE_PLAN,serialized(doc),*extra])


def choice_patch(model,spans):
    regions = [[spans[name].start,spans[name].stop] for name in MOPS["choices"]]
    header,patch = choice_reader("patch",regions,model).split(b"\n",1)
    pin,definitions = json.loads(header)
    return patch,pin,definitions


def choice_alignment(model,spans):
    chain = {k:model[spans[k]].decode() for k in MOPS["alignment"]}
    return json.loads(choice_reader("alignment",chain))


def choice_bindings(program,index):
    return json.loads(run_checker("reconciliation/choice_trials",["bind",str(index)],[serialized(program)]))


def choice_driver(model,spans,updated):
    targets = [model[spans[k]].decode() for k in MOPS["targets"]]
    templates = [(CHOICE_TRIALS/(name+".c.in")).read_bytes()
                 for name in ("Prelude","Observer","Run","Main")]
    return choice_reader("driver",[updated,targets],model,*templates)


def choice_sources(packet,model,spans,runtime):
    src = packet/"inputs/new/arm-v9.4-a"
    pins = dict(abi.source.pin.arm(src,"new")[0]["inputs"])
    files = {k:read(src/k,12<<20,pins[k]).decode() for k in MOPS["sail"]}
    files.update({k:model[spans[k]].decode() for k in [*MOPS["targets"][:2],"zfdiv_int"]})
    with TemporaryDirectory() as tmp:
        lib = Path(tmp)/"lib"
        shifts.gen.stage_library(packet/"inputs/releases/sail-0.19.tbz",lib)
        files["sail.c"] = read(lib/"sail.c",2<<20,runtime["source"]).decode()
    choice_reader("premises",files)


def run_mops():
    """Check the positive block-size candidate for the four MOPS execution bodies."""
    import effect_graph as graph
    import operand_proofs as proof

    parser = argparse.ArgumentParser(description=run_mops.__doc__)
    for key in ("packet","arm","inner","values","object","gmp","lean-bin"):
        parser.add_argument("--"+key,type=Path,required=key in ("packet","arm","inner","values"))
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--out",type=Path)
    group.add_argument("--archive",type=Path)
    a = parser.parse_args()
    check(bool(a.out)==bool(a.lean_bin),"use --lean-bin with --out")
    _,tables = proof.pinned(a.values,graph.VALUE_REPORT)
    programs = json.loads(tables["targets.json"])
    targets = MOPS["targets"]
    rows = {k:choice_bindings(programs[k],i) for i,k in enumerate(targets)}
    sigs,labels,_,_ = graph.inputs(a)
    sites = json.loads(choice_reader("sites",[[sigs[k]["parameters"] for k in targets],labels]))
    model = original(a.arm)
    spans = abi.census.index(model)
    chain = choice_alignment(model,spans)
    diff,pin,updated = choice_patch(model,spans)
    driver = choice_driver(model,spans,updated)
    _,inputs = run_checker("reconciliation/choice_trials",["trials"],[]).split(b"\n",1)
    runtime = proof.base.runtime(a.packet)
    choice_sources(a.packet,model,spans,runtime)
    if a.archive:
        observed = read(a.archive/"observed.bin",4<<20)
        binary = json.loads(read(a.archive/"report.json",1<<20,MOPS["report"]))["executable"]
    else:
        check(a.object and a.gmp,"supply --object and --gmp")
        observed,binary = shifts.run(a.packet,a.object,a.gmp.resolve(),Path("/usr/bin/clang"),driver,inputs)
    counts = json.loads(run_checker("reconciliation/choice_trials",["verify"],[observed]))
    info = dict(model=abi.dec.MODEL,values=graph.VALUE_REPORT,object=shifts.OBJECT,runtime=runtime,
                executable=binary,inputs=digest(inputs),counts=counts,patched=pin,
                records=len(observed)//32,calls=len(sites),positions=5*len(sites))
    docs = dict(targets=targets,sites=sites,variants=rows,alignment=chain)
    blobs = {"driver.c":driver,"observed.bin":observed,"choices.patch":diff}
    files = {"EffectMopsChoice":(proof.HERE/"EffectMopsChoice.lean").read_text()}
    proof.seal(a,MOPS["report"],files,docs,info,"import EffectMopsChoice",MOPS["negative"],blobs)


def original(arm):
    return read(arm/"compiler/fixed/arm-v9.4-a/c/armv9.c",512<<20,abi.dec.MODEL)


def choices(model):
    check(digest(model)==abi.dec.MODEL,"expected the repaired dispatch translation")
    spans = abi.census.index(model)
    diff,pin,definitions = choice_patch(model,spans)
    check(pin==MODEL,"choice policy drift")
    # Replace just the two definitions, preserving headers, generated
    # names, call sites, memory primitives and both startup/finish routines.
    replacements = []
    for name,body in zip(MOPS["choices"],definitions,strict=True):
        region = spans[name]
        check(body.count("new_"+name)==1,"ambiguous replacement")
        replacements.append((region.start,region.stop,body.replace("new_"+name,name).encode()))
    for start,end,body in sorted(replacements,reverse=True):
        model = model[:start]+body+model[end:]
    check(digest(model)==MODEL,"wrong integrated model")
    return model,diff


def inputs(packet,arm):
    model,diff = choices(original(arm))
    files = shifts.library(packet)
    patch = shifts.shift_runtime("patch",files["sail.c"])
    files["sail.c"] = shifts.shift_runtime("repair",files["sail.c"])
    check({k:digest(v) for k,v in files.items()}==RUNTIME,"wrong runtime")
    return model,files,{"choices.patch":diff,"arith-shiftr.patch":patch}


def load(build,*,policy=False):
    return (read(build/"armv9.c",512<<20,Policy.MODEL if policy else MODEL),
            {name:read(build/"lib"/name,1<<20,pin) for name,pin in RUNTIME.items()},
            read(build/"armv9.o",128<<20,Policy.OBJECT if policy else OBJECT))


def link(folder,gmp,driver,obj,files,flags=(),*,policy=False):
    """Use the same complete object and runtime sources in every native trial."""
    pin = Policy.OBJECT if policy else OBJECT
    check(digest(obj)==pin and {k:digest(v) for k,v in files.items()}==RUNTIME,
          "mixed or stale joint link")
    for name,data in files.items():
        (folder/name).write_bytes(data)
    (folder/"trial.c").write_bytes(driver)
    (folder/"armv9.o").write_bytes(obj)
    return link_trial(folder,gmp,flags,"trial")


def link_trial(folder,gmp,flags,output):
    """Link staged sources after the caller has checked the complete input set."""
    subprocess.run(["/usr/bin/clang","-Wl,-reproducible","-O0","-DHAVE_SETCONFIG",
                    "-I",gmp.resolve()/"include",*flags,"trial.c",*SOURCES,"armv9.o",
                    "-L",gmp.resolve()/"lib","-lgmp","-lz","-o",output],cwd=folder,check=True)
    return (folder/output).resolve()


def compile_model(folder,gmp,model,files,*,policy=False):
    pin = Policy.OBJECT if policy else OBJECT
    check(digest(model)==(Policy.MODEL if policy else MODEL),"wrong build source")
    folder.mkdir()
    (folder/"armv9.c").write_bytes(model)
    lib = folder/"lib"
    lib.mkdir()
    for name,data in files.items():
        (lib/name).write_bytes(data)
        if name.endswith(".h"):
            (folder/name).write_bytes(data)
    subprocess.run(["/usr/bin/clang","-I",gmp.resolve()/"include","-DHAVE_SETCONFIG","-O0",
                    "-w","-Dmain=armv9main","-c","armv9.c"],cwd=folder,check=True)
    obj = read(folder/"armv9.o",128<<20,pin)
    with TemporaryDirectory() as tmp:
        exe = link(Path(tmp),gmp,MAIN,obj,files,policy=policy)
        raw = exe.read_bytes()
    target = folder/"armv9"
    target.write_bytes(raw)
    target.chmod(0o755)
    return digest(raw)


EXECUTABLE = "8e340d51fd53b32e3cf56100be049d98809849f30561e71d2a529f56e3f2f7db"
REPORT = "771ef8c65ae859a52fbe6a0d35314f926ad51bad72503418b211e9a93426e8c3"


def unchanged(old,model):
    """Check all interstitial bytes as well as generated procedure bodies."""
    before,after = map(abi.census.index,(old,model))
    check(list(before)==list(after),"changed generated symbol inventory")
    pos = end = 0
    changed = {}
    for name,b in before.items():
        a = after[name]
        check(old[pos:b.start]==model[end:a.start],"unexpected edit before "+name)
        if old[b]!=model[a]:
            changed[name] = [digest(old[b]),digest(model[a])]
        pos,end = b.stop,a.stop
    check(old[pos:]==model[end:] and set(changed)==set(MOPS["choices"]),"wrong edits")
    callers = {key:[name for name,s in after.items()
                    if name!=key and (key+"(").encode() in model[s]] for key in changed}
    check(set(callers[MOPS["choices"][0]])==set(MOPS["targets"][:2]) and
          set(callers[MOPS["choices"][1]])==set(MOPS["targets"][2:]),"unexpected choice callers")
    return dict(functions=len(before),changed=changed,callers=callers)


GUARDS = Path(__file__).with_name("constraint_guards")
POLICY = read(GUARDS/"profile.json",16384,"da7082e9abb8843f3bc474146bf192f3728066c6236e606c2e6c9fdc3b1e5df9")
PROFILE = json.loads(POLICY)
check(PROFILE["parent"]==REPORT and PROFILE["runtime"]==RUNTIME,"different joint parent")


def guard_reader(mode,*inputs):
    from dispatch_audit import invoke
    return invoke("constraint_guards",[mode],*inputs)


def policy_rows(packet):
    base = packet/"inputs/new/arm-v9.4-a"
    files = {k:read(base/k,12<<20,h) for k,h in abi.source.pin.arm(base,"new")[0]["inputs"]}
    return guard_reader("source",list(files),*files.values()),b"\n".join(files.values())


class Policy:
    """The constrained variant of this build, shared by the execution hosts."""
    build = sys.modules[__name__]
    MODEL,OBJECT,EXECUTABLE = PROFILE["model"],PROFILE["object"],PROFILE["executable"]
    REPORT,FALLBACK = PROFILE["report"],PROFILE["fallback"]
    CALL,CONSTRAINT_REPORT = PROFILE["call"],PROFILE["constraints"]

    @staticmethod
    def source(packet):
        rows,text = policy_rows(packet)
        return {(k,n):(key,items) for k,n,key,items,_ in json.loads(rows)},text.decode()

    @staticmethod
    def select(sites):
        return json.loads(guard_reader("select",list(sites.values())))

    @staticmethod
    def apply(code,rules):
        span = abi.census.index(code)[Policy.CALL]
        patch,model = guard_reader("edit",[span.start,span.stop,rules],code).split(b"\n",1)
        return model,json.loads(patch).encode()

    @staticmethod
    def inputs(packet,arm):
        rows,_ = policy_rows(packet)
        model,files,_ = inputs(packet,arm)
        return policy_variant(model,files,rows)

    @staticmethod
    def verify_folder(folder,model,files):
        return verify_folder(folder,model,files,policy=True)


def policy_variant(base,files,rows):
    rules = json.loads(guard_reader("rules",rows))
    model,patch = Policy.apply(base,rules)
    check(digest(model)==Policy.MODEL,"changed policy source")
    return model,files,patch,rules


def policy_build(a):
    rows,text = policy_rows(a.packet)
    base,files,_ = inputs(a.packet,a.arm)
    model,_,patch,rules = policy_variant(base,files,rows)
    if not a.constraints:
        chosen,report = guard_reader("manifest",POLICY,rows,patch).splitlines(keepends=True)
        pin = digest(report)
        print("Policy",pin,len(rules),"changed keys",flush=True)
        check(pin==Policy.REPORT,"different policy report")
        return model,files,{"constraints.patch":patch,"rules.json":chosen,"report.json":report}

    # Keep the reverse edit, enum comparison, fallback and return-path
    # observations independent of the combined guard and receipt reader.
    import operand_proofs as proof
    spans = abi.census.index(model)
    span = spans[Policy.CALL]
    prior = guard_reader("recover",[span.start,span.stop,rules],model,base).decode()
    def body(name):
        return prior if name==Policy.CALL else model[spans[name]].decode()
    code,source = model.decode(),text.decode()
    enums = [abi.compare_enum(k,source,code) for k in ("Unpredictable","Constraint")]
    proof.observation_choices(source,code,body,PROFILE["names"])
    alu = body("zALUExceptionReturn").strip()
    claims = read(GUARDS/"claims.json",1<<20)
    header,module = guard_reader("proof",POLICY,claims,rows,
        [*enums,digest(alu.encode()),proof.return_observation(alu)],
        [[k,s.start,s.stop] for k,s in spans.items()],text,model,files["sail.h"],files["sail_failure.c"],
        read(GUARDS/"ALUExceptionReturn.sail",65536),read(GUARDS/"ConstraintRows.lean.in",65536)).split(b"\n",1)
    data,report = json.loads(header)
    plan = json.loads(claims)
    lean = dict(IntegratedPolicy=(proof.HERE/"IntegratedPolicy.lean").read_text(),ConstraintRows=module.decode())
    print(report,flush=True)
    proof.seal(a,Policy.CONSTRAINT_REPORT,lean,data,report,plan["imports"],plan["controls"])


def verify_folder(folder,model,files,*,policy=False):
    c,runtime,obj = load(folder,policy=policy)
    check(c==model and runtime==files,"staged input drift")
    for name,data in files.items():
        if name.endswith(".h"):
            check(read(folder/name,1<<20)==data,"changed build header")
    read(folder/"armv9",128<<20,Policy.EXECUTABLE if policy else EXECUTABLE)
    return obj


def main(policy=False):
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("packet","arm","build","gmp"):
        parser.add_argument("--"+key,type=Path,required=key in ("packet","arm"))
    if policy:
        parser.add_argument("--constraints",action="store_true",help="check guards and replay the policy proof")
        parser.add_argument("--lean-bin",type=Path)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--out",type=Path)
    mode.add_argument("--archive",type=Path)
    a = parser.parse_args()
    if policy:
        if a.constraints:
            check(not a.gmp and not a.build,"do not use --gmp or --build for --constraints")
            return policy_build(a)
        check(not a.lean_bin,"use --lean-bin only for --constraints")
        model,files,items = policy_build(a)
    else:
        model,files,items = inputs(a.packet,a.arm)
        comparison = unchanged(original(a.arm),model)
    if a.out:
        check(a.build and a.gmp,"specify a fresh --build and --gmp")
        check(not a.out.exists() and not a.build.exists(),"use new folders")
        exe = compile_model(a.build,a.gmp,model,files,policy=policy)
        check(exe==(Policy.EXECUTABLE if policy else EXECUTABLE),"unexpected full link "+exe)
        verify_folder(a.build,model,files,policy=policy)
        smoke = subprocess.run([(a.build/"armv9").resolve(),"--help"],check=True,
                               stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=30)
        output = smoke.stdout
    else:
        if a.build:
            verify_folder(a.build,model,files,policy=policy)
        if not policy:
            output = read(a.archive/"help.txt",1<<16)
    if a.out or not policy:
        check(digest(output)==PROFILE["interface"],"wrong emulator interface")
    if not policy:
        items.update({"main.c":MAIN,"help.txt":output})
        manifest = dict(original=abi.dec.MODEL,originalRuntime=shifts.SHIFT_BASE,model=MODEL,
                        executable=EXECUTABLE,object=OBJECT,runtime=RUNTIME,comparison=comparison,
                        files={name:digest(v) for name,v in items.items()})
        items["report.json"] = serialized(manifest)
        pin = digest(items["report.json"])
        print("Joint build",pin,comparison["functions"],"generated definitions",flush=True)
        check(pin==REPORT,"different integrated build report")
    if a.out:
        a.out.mkdir()
        for k,v in items.items():
            (a.out/k).write_bytes(v)
    else:
        check({p.name for p in a.archive.iterdir()}==items.keys(),"wrong build inventory")
        for k,v in items.items():
            check(read(a.archive/k,1<<20)==v,"changed "+k)


TRIALS = "reconciliation/joint_trials"
TRIAL_REPORT = "ccdbdfaf031df391f33ec733774bd873c4e69dc8074409043f87104692d5dcf5"
POLICY_TRIAL_REPORT = "5c876e10b264d579dc739a4136998f0489025f3c042867c1dc67545b3001edd8"


def trial_case(stage, requests, metadata, *files, templates=()):
    paths = [Path(__file__).with_name("joint_trials")/(k+".c.in") for k in templates]
    raw = run_checker(TRIALS,[stage],[serialized(metadata),*files],trailing=paths)
    framing,body = raw.split(b"\n",1)
    coverage,n = json.loads(framing)
    check(0<n<len(body),"trial framing")
    return "a32" if stage=="exception" else stage,body[n:],requests,body[:n],coverage


def trial_suites(a,model,rules=None):
    """Regenerate independent requests, oracles and observations for joint_trials."""
    import effect_graph as ranges
    import effect_vector as vector
    from operand_proofs import COUNT_REPORT, count_harness, count_cases, count_traps, pinned
    if rules is not None:
        _,sail = Policy.source(a.packet)
        enums = [abi.compare_enum(k,sail,model.decode()) for k in ("Unpredictable","Constraint")]
        yield trial_case("policy",b"",[*enums,rules],templates=["Policy"])
    _,data = pinned(a.inner/"effects",COUNT_REPORT)
    rows = json.loads(data["rows.json"])
    driver = count_harness(model,rows,json.loads(data["calls.json"]))
    raw,expected,groups = count_cases(rows,json.loads(data["counts.json"]))
    count_traps(data["traps.bin"])
    yield trial_case("count",raw,[len(rows),groups],driver,expected,data["effects.c"],
                     data["traps.bin"],data["observed.bin"])
    for stage in ("vector","predicate","remaining"):
        pin = vector.REPORT if stage=="vector" else vector.STAGES[stage]["report"]
        _,data = pinned(a.effects/stage,pin)
        rows = json.loads(data["rows.json"])
        driver = vector.trial_harness(stage,model,rows)
        raw,expected,labels = vector.trial_records(stage,rows)
        if stage=="vector":
            _,data = pinned(a.effects/"vector-native",vector.TRIAL_REPORT)
            denied = data["traps.bin"]
        else:
            denied = data["denied.bin"]
        vector.verify(stage,labels,expected,data["observed.bin"],denied)
        yield trial_case(stage,raw,[len(rows),len(labels)],driver,expected,data["driver.c"],denied)
    _,data = pinned(a.effects/"search",vector.SEARCH["report"])
    _,forms = pinned(a.arm/"compiler/execution-formals",abi.REPORT)
    sig = json.loads(forms["signatures.json"])[vector.SEARCH["target"]]
    driver = vector.search_driver(model,sig)
    raw,expected,_ = vector.trial_records("search",sig["finite"])
    observed = data["observed.bin"]
    vector.native("verify-search",expected,observed)
    yield trial_case("search",raw,{},driver,observed,data["driver.c"])
    _,data = pinned(a.effects/"a32",A32["report"])
    rows = json.loads(data["rows.json"])
    driver = a32_driver(model,rows)
    raw,expected,results,details = a32_cases(rows,"clamped")
    labels = serialized(details)
    check(a32_trial("compare",labels,data["clamped.bin"],expected)==b"ok","A32 observations")
    if rules is None:
        yield trial_case("a32",raw,results,driver,expected,data["trial.c"])
    else:
        yield trial_case("exception",raw,results,driver,expected,data["trial.c"],labels,model,
                         templates=["Trap","Denied"])
    _,data = pinned(a.effects/"ranges",ranges.RANGE_REPORT)
    raw,expected,_,inside,outside = ranges.conversion_trials(data["patterns.json"])
    yield trial_case("lp64",raw,dict(inside=inside,outside=outside),
                     (ranges.CONVERSIONS/"trial.c.in").read_bytes(),expected)


def trials(second):
    """Replay joint execution suites or link them against a fresh verified build."""
    p = argparse.ArgumentParser(description=trials.__doc__)
    for name in ("packet","arm","effects","inner","build","gmp"):
        p.add_argument("--"+name,type=Path,required=name not in ("build","gmp"))
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--out",type=Path)
    mode.add_argument("--archive",type=Path)
    a = p.parse_args()
    if second:
        model,files,_,rules = Policy.inputs(a.packet,a.arm)
        parents = dict(build=Policy.REPORT,previous=TRIAL_REPORT)
        pin = POLICY_TRIAL_REPORT
    else:
        model,files,_ = inputs(a.packet,a.arm)
        parents = dict(build=REPORT,model=MODEL,object=OBJECT,runtime=RUNTIME)
        rules,pin = None,TRIAL_REPORT
    if a.out:
        check(a.build and a.gmp,"need --build and --gmp")
        obj = verify_folder(a.build,model,files,policy=second)
    else:
        saved = json.loads(read(a.archive/"report.json",1<<20,pin))
    rows = {}
    for name,driver,raw,expected,coverage in trial_suites(a,model,rules):
        if a.out:
            with TemporaryDirectory() as td:
                exe = link(Path(td),a.gmp,driver,obj,files,policy=second)
                binary = digest(exe.read_bytes())
                run = subprocess.run([exe],input=raw,capture_output=True,timeout=240,cwd=td,check=True)
            args,extra = ["run",binary],[run.stdout,run.stderr]
        else:
            args,extra = ["replay",saved["trials"][name]["binary"]],[]
        rows[name] = json.loads(run_checker(TRIALS,args,[driver,raw,expected,serialized(coverage),*extra]))
        print(name,coverage,flush=True)
    report = run_checker(TRIALS,["seal-policy" if second else "seal"],[serialized(parents),serialized(rows)])
    print("Policy trials" if second else "Integrated trials",digest(report))
    publish(a,pin,{"report.json":report})


if __name__=="__main__":
    if sys.argv[1:2]==["--run-mops"]:
        del sys.argv[1]
        run_mops()
    elif sys.argv[1:2] in (["--trials"],["--policy-trials"]):
        trials(sys.argv.pop(1)=="--policy-trials")
    elif sys.argv[1:2]==["--run-policy"]:
        del sys.argv[1]
        main(policy=True)
    else:
        main()
