"""Run the decoder-edge, terminal, flag, barrier and register proof and emulator processes for the Makoto readers."""
import argparse
from collections import Counter
import json
import os
import re
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import dispatch_audit as audit
from dispatch_audit import DecoderSignatures as formals
import regenerated_tokens as gen
from path_evidence import digest
import thumb_gate
import top_reader
import top_variant_reader
import thumb_reset as reset
import top_lower

check, read = gen.check, gen.read
EDGES="9f02320d60472b40bbb48260e2cd6fe86cf73ba9356f4e5dd64dc365138b14eb"
HERE=Path(__file__).resolve().parent
CALLS="b16b488db2b1bad08ec90623bb75b08bf96113f479e096ee9111b4b911d53cf4"
RETRY="ee1893db3e521d92208df7cb4414dec441255fca076a623e729ca41f9906b59b"
PIN="fd4b275af79fedbf20a0557792aab6d489cb1899c110d17dfa7d51deb008b445"
BUILDS = ("fixed", "no-fold")
OBJECTS = ("4d9c8abf10047b6a29c4700923148894e3dee86cac7553cfd4782e8a5d600e23",
           "b20c7bcfd236821e0c78f1775b07f945020c8ede6dd0050e6b513d9cbc5f14dc")
MODELS = (formals.MODEL, "8663cfdfca7511dd98a635fe9d22a352c9ecd1a119ab4d77892419a225f39f5f")
BARRIERS = "9916c5211dc424e34fc574751a110b378c0f45e645a838c933425e5d59169366"


def edge(mode,*inputs):
    return audit.invoke("decoder_edges",[mode],*inputs)


def native_index(model):
    return {name:slice(a,b) for name,(a,b) in json.loads(edge("index",model)).items()}


def sources(packet):
    root=packet/"inputs/new/arm-v9.4-a"
    meta=gen.arm_info(root, "new")
    text={name:read(root/name,12<<20,sha) for name,sha in meta["inputs"]}
    names=audit.dispatch_c.INSTRUCTIONS
    with TemporaryDirectory() as tmp:
        lib=Path(tmp)/"lib"
        gen.stage_library(packet/"inputs/releases/sail-0.19.tbz",lib)
        library=(lib/"concurrency_interface/barrier.sail").read_bytes()
        raw=edge("sources",names,text["src/interface.sail"],library,*(text[k] for k in names))
    handlers,erased=json.loads(raw)
    return b"\n".join(text.values()).decode(),handlers,erased


def run_edges(args):
    signatures=read(args.formals,2<<20,formals.FORMALS)
    model=read(args.model,512<<20,formals.MODEL)
    source,handlers,erased=sources(args.packet)
    observed=edge("observe",[handlers,erased],signatures,source.encode(),model)
    refs,short=json.loads(observed)
    cases=edge("cases",short)
    leaves=read(HERE/"DecodeLeaves.lean",1<<20)
    print("Direct sites",sum(r[1] for r in refs.values()),sum(r[2] for r in refs.values()),
          "erased",dict(Counter(t["leaf"] for t in short.values())),flush=True)
    if args.archive:
        stored=read(args.archive/"report.json",2<<20,EDGES)
        logs=json.loads(stored)["results"]
    else:
        check(args.lean_bin,"supply --lean-bin")
        files=dict(DecodeLeaves=leaves.decode(),DecodeCases=cases.decode())
        with TemporaryDirectory() as tmp:
            logs=audit.replay(files,Path(tmp)/"proof",args.lean_bin.resolve(),1)
    report=edge("report",observed,leaves,logs,model,signatures)
    if args.archive:
        check(stored==report and read(args.archive/"DecodeCases.lean",1<<20)==cases,
              "different execution edges")
        print("Matched 3,939 decoder bodies and 30 final unit reductions. No Lean execution.")
        return
    args.out.mkdir()
    (args.out/"DecodeCases.lean").write_bytes(cases)
    (args.out/"report.json").write_bytes(report)
    print(digest(report))


def native(mode,*inputs):
    return audit.invoke("terminal_group",[mode],*inputs)


def driver():
    return native("driver",(reset.HERE/"thumb_machine.c").read_bytes()).decode()


def examples(tables,short):
    forced=audit.classify(tables[0])
    return json.loads(native("examples",tables,short,forced))


def build(packet,model,obj,work,gmp,clang):
    work.mkdir()
    abi=reset.abi(model)
    (work/"thumb_abi.h").write_text(abi)
    (work/"terminal.c").write_text(driver())
    gen.stage_library(packet/"inputs/releases/sail-0.19.tbz",work/"lib")
    for filename,pin in reset.NEW_RUNTIME.items():
        (work/filename).write_bytes(reset.checked(work/"lib"/filename,pin))
    names=["terminal.c","elf.c","rts.c","sail.c","sail_failure.c","sail_config.c","cJSON.c"]
    flags=[str(clang),"-O0","-DHAVE_SETCONFIG","-I",str(gmp/"include")]
    subprocess.run(flags+[*names,obj,"-L",str(gmp/"lib"),"-lgmp","-lz","-o","machine"],
                   cwd=work,check=True)
    return dict(model=digest(model),object=gen.file_sha(obj),program=gen.file_sha(work/"machine"),
                header=digest(abi.encode()),driver=digest(driver().encode()))


def run_terminal(work,examples):
    commands=json.loads(native("plan",examples))
    out={name:[] for name,_,_,_ in commands}
    completed=[]
    for name,mode,word,count in commands:
        for flags in range(count):
            cp=subprocess.run([work/"machine",str(mode),str(word),str(flags)],
                              cwd=work,timeout=60,capture_output=True)
            completed.append((name,cp))
    pairs=json.loads(native("parse",[cp.stdout.decode() for _,cp in completed]))
    for (name,cp),pair in zip(completed,pairs,strict=True):
        out[name].append([cp.returncode,cp.stderr.decode(),pair])
    return out


def queries(source,model,index,retry=False):
    def body(name):
        return model[index["z"+name]].decode()
    features={k:body(k) for k in ("HaveSBExt","HaveSelfHostedTrace","HaveFeatCLRBHB","EndOfInstruction")}
    native("features",source.encode(),features)
    # Keep the independent Thumb expression interpreter. Pass all calls,
    # including their arguments, to the native finite-domain checker.
    gate=thumb_gate
    c={k:body(k) for k in gate.C_NAMES}
    projected,_=read_getters(c,model,index)
    tests=gate.values(source,source,source,projected)
    it=gate.parse("InITBlock",c["InITBlock"],"bool",("unit",))
    trace=[]
    for mode in (0,1):
        functions={"zCurrentInstrSet":lambda _:mode,"eq_zInstrSet":lambda x,y:int(x==y)}
        trace.append([gate.execute(it,{"zInstrSet_T32":1,"zPSTATE.zIT":flags},0,functions=functions)
                      for flags in range(256)])
    return json.loads(native("unconditional" if retry else "queries",[tests,trace,top_lower.ERRORS]))


def call_inputs(packet,arm):
    c=arm/"compiler"
    file=c/"fixed/arm-v9.4-a/c/armv9.c"
    formals_path=c/"formals/formals.json"
    files,more,_,base=audit.binding_inputs(packet,arm,c/"fixed/dispatch.json",formals_path)
    cases=json.loads(read(c/"edges/report.json",2<<20,EDGES))
    bound=json.loads(read(c/"bindings/report.json",1<<20,audit.BINDINGS))
    short=cases["erased"]
    leaves=dict(DecodeLeaves=(HERE/"DecodeLeaves.lean").read_text(),DecodeCases=edge("cases",short).decode())
    closure=files|more|leaves
    old=base["outputs"]|bound["outputs"]|cases["results"]
    native("closure",[leaves,cases["proof"],more,bound["inputs"]["modules"],closure,old])
    model=read(file,512<<20,formals.MODEL)
    tables=queries(sources(packet)[0],model,native_index(model))
    step=(HERE/"TerminalStep.lean").read_text()
    gen=native("calls",short,read(formals_path,2<<20,audit.FORMALS),tables).decode()
    doc=dict(bindings=audit.BINDINGS,edges=EDGES,step=digest(step.encode()),program=digest(gen.encode()))
    return closure|dict(TerminalStep=step,TerminalProgram=gen),old,doc


def retry_inputs(packet,arm):
    c=arm/"compiler"
    original=json.loads(read(c/"linked/report.json",2<<20,audit.LINKED))
    files,identity=audit.linked_modules(arm/"dispatch",c/"variant",c/"fixed/dispatch.json",c/"pending")
    check(original["inputs"]==identity,"changed linked proof")
    samples=json.loads(read(c/"terminal-boot/report.json",1<<20,PIN))
    model=read(c/"fixed/arm-v9.4-a/c/armv9.c",512<<20,formals.MODEL)
    source,handlers,_=sources(packet)
    index=native_index(model)
    keys=["zdecode_aarch32_instrs_"+name for name in ("IT_T1enc_A_txt","B_T3enc_A_txt","MSR_i_A1enc_AS_txt")]
    native("paths",[{k:handlers[k] for k in keys},{k:model[index[k]].decode() for k in keys}])
    queries(source,model,index,True)
    script=(HERE/"DecodeRetry.lean").read_text()
    tables=audit.read_source(packet/"inputs/new/arm-v9.4-a")
    generated=native("retry",tables,samples["examples"]).decode()
    return (files|dict(DecodeRetry=script,RetryCases=generated),original["outputs"],
            dict(boot=PIN,parent=audit.LINKED,script=digest(script.encode()),cases=digest(generated.encode())))


def verified_retry(packet,arm):
    files,previous,meta=retry_inputs(packet,arm)
    proof=json.loads(read(arm/"compiler/retry/report.json",1<<20,RETRY))
    native("retry-claims",files["RetryCases"].encode(),proof["log"].encode())
    check(dict(**meta,log=proof["log"])==proof,"changed parent theorem")
    logs=previous|{"DecodeRetry":"","RetryCases":proof["log"]}
    check(files.keys()==logs.keys() and len(logs)==89,"different theorem imports")
    return files,logs


def proofs(args):
    if args.calls:
        files,prior,meta=call_inputs(args.packet,args.arm)
        module,pin="TerminalProgram",CALLS
    else:
        files,prior,meta=retry_inputs(args.packet,args.arm)
        module,pin="RetryCases",RETRY
    body=files[module].encode()
    if args.archive:
        report=json.loads(read(args.archive/"report.json",1<<20,pin))
        extra=report["results"] if args.calls else report["log"]
    else:
        check(args.lean_bin,"supply --lean-bin")
        with TemporaryDirectory() as tmp:
            logs=audit.replay(files,Path(tmp).resolve()/"proof",args.lean_bin.resolve(),args.jobs)
        if args.calls:
            extra={k:logs.pop(k) for k in ("TerminalStep",module)}
        else:
            extra=logs.pop(module)
            check(not logs.pop("DecodeRetry").strip(),"unexpected retry report")
        check(logs==prior,"different parent reports")
    if args.calls:
        native("call-claims",extra)
        result=dict(**meta,results=extra)
    else:
        native("retry-claims",body,extra.encode())
        result=dict(**meta,log=extra)
    file=module+".lean"
    if args.archive:
        check(result==report and read(args.archive/file,1<<20)==body,"changed terminal proof")
        if args.calls:
            print("Matched 30 terminal handlers and 768 predicate inputs. No Lean execution.")
        else:
            print("Matched 30 decoder paths including 18 retries. No Lean execution.")
        return
    args.out.mkdir()
    (args.out/file).write_bytes(body)
    gen.write(args.out/"report.json",result)
    if args.calls:
        print("Rebuilt 138 modules.",gen.file_sha(args.out/"report.json"))
    else:
        print(gen.file_sha(args.out/"report.json"))


def inputs(packet,arm):
    raw=json.loads(read(arm/"dispatch/report.json",2<<20,audit.REPORT))
    files={k:read(arm/"dispatch"/(k+".lean"),8<<20,h).decode() for k,h in raw["modules"].items()}
    check(audit.verified(files,raw["reports"])==82,"wrong parent proof")
    c=arm/"compiler"
    step=json.loads(read(c/"terminal/report.json",1<<20,CALLS))
    leaves=json.loads(read(c/"edges/report.json",2<<20,step["edges"]))
    model=read(c/"fixed/arm-v9.4-a/c/armv9.c",512<<20,formals.MODEL)
    meta=json.loads((c/"fixed/build.json").read_bytes())
    tables=audit.read_source(packet/"inputs/new/arm-v9.4-a")
    rows=examples(tables,leaves["erased"])
    source=native("boot",tables,rows).decode()
    return model,meta["object_sha256"],rows,files,raw["reports"],source


def barrier(mode,*inputs):
    return audit.invoke("barrier_group",[mode],*inputs)


def barrier_modules(packet,arm):
    # The same C grammar is shared with the fetch and register readers.
    # Preserve its complete input to the Makoto control-flow projection.
    from top_reader import ControlReader, flatten

    source=barrier("source",sources(packet)[0].encode())
    with TemporaryDirectory() as tmp:
        lib=Path(tmp)/"lib"
        gen.stage_library(packet/"inputs/releases/sail-0.19.tbz",lib)
        names=("sail_failure.c","sail.c","concurrency_interface/barrier.sail")
        runtime=barrier("runtime",*((lib/name).read_bytes() for name in names))
    headers,parts={},{}
    for kind,pin in zip(BUILDS,MODELS,strict=True):
        model=read(arm/"compiler"/kind/"arm-v9.4-a/c/armv9.c",512<<20,pin)
        headers[kind]=digest(reset.abi(model).encode())
        parts[kind]=json.loads(barrier("fixed" if kind=="fixed" else "control",model))
        del model
    barrier("paired",parts["fixed"],parts["no-fold"])
    parsed=[]
    for raw in json.loads(barrier("requests",parts["fixed"])):
        reader=ControlReader(raw,True)
        result,name,args=reader.c_head()
        body=flatten(reader.block())
        parsed.append([result,name,args,body,reader.tokens,reader.peek()])
    emitted,stats,edits,expected=json.loads(barrier("emit",parsed))
    samples=json.loads(barrier("examples"))
    tables=audit.read_source(packet/"inputs/new/arm-v9.4-a")
    paths=native("steps",tables,samples)
    modules=dict(Barrier=(HERE/"Barrier.lean").read_text(),BarrierOutcome=(HERE/"BarrierOutcome.lean").read_text(),
                 BarrierC=emitted,BarrierCases=barrier("cases",paths).decode())
    meta=dict(parent=RETRY,sail=json.loads(source),runtime=json.loads(runtime),projected=stats,
              parts=parts,expected=expected,header=headers,driver=digest(driver().encode()),
              model=dict(zip(BUILDS,MODELS,strict=True)),object=dict(zip(BUILDS,OBJECTS,strict=True)))
    return samples,modules,edits,meta


def barrier_trials(args,runs,samples):
    runs.mkdir()
    for kind,obj,pin,sha in zip(BUILDS,args.objects,OBJECTS,MODELS,strict=True):
        model=read(args.arm/"compiler"/kind/"arm-v9.4-a/c/armv9.c",512<<20,sha)
        check(gen.file_sha(obj)==pin,"wrong Arm object")
        with TemporaryDirectory() as tmp:
            work=Path(tmp).resolve()/"build"
            meta=build(args.packet,model,obj.resolve(),work,args.gmp.resolve(),args.clang)
            data=run_terminal(work,samples)
        gen.write(runs/(kind+".json"),data)
        gen.write(runs/(kind+"-build.json"),meta)
        print(kind,sum(map(len,data.values())),gen.file_sha(runs/(kind+".json")),flush=True)


def run_barriers(args):
    files,base=verified_retry(args.packet,args.arm)
    samples,modules,edits,bundle=barrier_modules(args.packet,args.arm)
    all_files=modules|dict(BarrierEdits=edits)
    if args.archive:
        stored=read(args.archive/"report.json",1<<20,BARRIERS)
        for name,text in all_files.items():
            check(read(args.archive/(name+".lean"),1<<20)==text.encode(),"changed module "+name)
        logs=json.loads(stored)["logs"]
        diagnostics=read(args.archive/"edits.log",1<<20)
        runs=args.archive/"runs"
    else:
        check(args.gmp and args.objects and args.lean_bin,"supply --lean-bin --objects and --gmp")
        args.out.mkdir()
        runs=args.out/"runs"
        barrier_trials(args,runs,samples)
        lean=args.lean_bin.resolve()
        with TemporaryDirectory() as tmp:
            work=Path(tmp).resolve()/"proof"
            logs=audit.replay(files|modules,work,lean,args.jobs)
            for name,log in base.items():
                check(logs.pop(name)==log,"changed parent "+name)
            (work/"BarrierEdits.lean").write_text(edits)
            cp=subprocess.run([lean/"lean","-j1","-s131072","BarrierEdits.lean"],cwd=work,
                              env=dict(os.environ,LEAN_PATH=str(work),LEAN_NUM_THREADS="1"),
                              capture_output=True,timeout=240)
            check(cp.returncode==1 and not cp.stderr,"unexpected Lean result for barrier controls")
            diagnostics=cp.stdout
    bundle.update(modules=all_files,logs=logs,
                  builds={k:json.loads(read(runs/(k+"-build.json"),1<<16)) for k in BUILDS})
    prior=args.arm/"compiler/terminal-boot"
    parent=json.loads(read(prior/"report.json",1<<20,PIN))
    captured=read(prior/"observed.json",2<<20,parent["observations"])
    result=barrier("report",bundle,diagnostics,parent["examples"],captured,
                   *(read(runs/(k+".json"),2<<20) for k in BUILDS))
    if args.archive:
        check(stored==result,"changed barrier evidence")
        print("Matched 100 barrier words, 204 proof checks, seven edits and 2,120 reset trials offline.")
        return
    for name,text in all_files.items():
        (args.out/(name+".lean")).write_text(text)
    (args.out/"edits.log").write_bytes(diagnostics)
    (args.out/"report.json").write_bytes(result)
    summary=json.loads(result)["native"]["per_build"]
    print({k:summary[k] for k in ("total","assertions","returns","fields")},digest(result))


FLAGS="e38cacb6a5dc07524a86ddc904c3e550beae9e00e820037c74703c5a3a43e168"


def flag(mode,*inputs):
    return audit.invoke("flag_group",[mode],*inputs)


def flag_code(packet,model):
    from top_reader import ControlReader

    root=packet/"inputs/new/arm-v9.4-a"
    inputs=gen.arm_info(root, "new")["inputs"]
    flag("sail",b"\n".join(read(root/name,12<<20,h) for name,h in inputs))
    requests,parts=json.loads(flag("extract",model))
    parsed=[]
    for source in requests:
        rd=ControlReader(source,True)
        result,name,args=rd.c_head()
        parsed.append([result,name,args,rd.block(),rd.peek()])
    return dict(FlagRetry=(HERE/"FlagRetry.lean").read_text(),FlagWrite=flag("emit",parsed).decode()),parts


def checked_modules(lean,checked,parent,prior,modules):
    with TemporaryDirectory() as tmp:
        work=Path(tmp).resolve()/"proof"
        if not checked:
            logs=audit.replay(parent|modules,work,lean,2)
            for name,log in prior.items():
                check(logs.pop(name)==log,"changed import "+name)
            return logs
        # Only reuse the local objects of a preceding trusted proof build.
        work.mkdir()
        for name,text in parent.items():
            check((checked/(name+".lean")).read_bytes()==text.encode(),"different parent "+name)
            obj=checked.resolve()/(name+".olean")
            check(obj.is_file(),"missing parent "+name)
            (work/obj.name).symlink_to(obj)
        env=dict(os.environ,LEAN_PATH=str(work),LEAN_NUM_THREADS="1")
        version=subprocess.check_output([lean/"lean","--version"],env=env,cwd=work,text=True)
        check(version.startswith("Lean (version 4.30.0,"),"need Lean 4.30.0")
        logs={}
        for name,text in modules.items():
            (work/(name+".lean")).write_text(text)
            logs[name]=audit.lean_module(name,work,lean,env)[0]
        return logs


def flag_trials(args,code,header):
    check(gen.file_sha(args.object)==OBJECTS[0],"different Arm object")
    with TemporaryDirectory() as tmp:
        work=Path(tmp).resolve()
        (work/"thumb_abi.h").write_text(header)
        (work/"flags.c").write_text(code)
        gen.stage_library(args.packet/"inputs/releases/sail-0.19.tbz",work/"lib")
        for name,pin in reset.NEW_RUNTIME.items():
            (work/name).write_bytes(reset.checked(work/"lib"/name,pin))
        tool=work/"flags"
        gmp=args.gmp.resolve()
        subprocess.run([args.clang.resolve(),"-Wl,-reproducible","-O0","-DHAVE_SETCONFIG","-I",gmp/"include",
                        "flags.c","elf.c","rts.c","sail.c","sail_failure.c","sail_config.c","cJSON.c",
                        args.object.resolve(),"-L",gmp/"lib","-lgmp","-lz","-o",tool],cwd=work,check=True)
        rows={}
        for name,word in json.loads(flag("schedule")).items():
            results=[]
            for state in range(16):
                p=subprocess.run([tool,str(word),str(state)],cwd=work,capture_output=True,timeout=120,check=True)
                check(not p.stderr,"unexpected diagnostic")
                results.append(p.stdout.decode())
            rows[name]=json.loads(native("parse",results))
            print(name,len(rows[name]),"boot trials",flush=True)
        return dict(program=gen.file_sha(tool),rows=rows)


def run_flags(args):
    parent,prior=verified_retry(args.packet,args.arm)
    model=read(args.arm/"compiler/fixed/arm-v9.4-a/c/armv9.c",512<<20,MODELS[0])
    modules,definitions=flag_code(args.packet,model)
    header=reset.abi(model)
    code=flag("driver",driver().encode()).decode()
    if args.archive:
        check(not any((args.checked,args.lean_bin,args.object,args.gmp)),"unexpected build inputs")
        stored=read(args.archive/"report.json",1<<20,FLAGS)
        for name,text in modules.items():
            check(read(args.archive/(name+".lean"),1<<20)==text.encode(),"changed module "+name)
        report=json.loads(stored)
        logs,observed=report["logs"],report["native"]
    else:
        check(args.lean_bin and args.object and args.gmp,"supply --lean-bin --object --gmp")
        logs=checked_modules(args.lean_bin.resolve(),args.checked,parent,prior,modules)
        observed=flag_trials(args,code,header)
    count=audit.verified(modules,logs)
    result=flag("report",dict(parent=RETRY,model=MODELS[0],object=OBJECTS[0],driver=code,header=header,
                              definitions=definitions,modules=modules,logs=logs,conclusions=count,native=observed))
    if args.archive:
        check(stored==result,"different flag evidence")
        print("Matched three A64 flag words, nine proof checks and 48 reset trials offline.")
        return
    args.out.mkdir()
    for name,text in modules.items():
        (args.out/(name+".lean")).write_text(text)
    (args.out/"report.json").write_bytes(result)
    print(count,digest(result))


FEATURES="730e40e3326a5a761a279d85f5c6cf0c6233cf68d940458c1f6120034071bde4"


def sail_function(name,text):
    return flag("first",text.encode(),name.encode()).decode()


def feature_source(text):
    return json.loads(flag("features",text.encode()))


def feature_bodies(text,model):
    inventory=flag("features",text)
    flag("current",text,inventory)
    bodies=flag("storage",inventory,model)
    flag("validate",inventory,bodies)
    return inventory,bodies


def run_feature_bank(args):
    import execution_dimensions as dimensions

    check(args.flag_archive and args.dimensions,"supply --flag-archive and --dimensions")
    root=args.packet/"inputs/new/arm-v9.4-a"
    inputs=gen.arm_info(root, "new")["inputs"]
    text=b"\n".join(read(root/name,12<<20,h) for name,h in inputs)
    model=read(args.arm/"compiler/fixed/arm-v9.4-a/c/armv9.c",512<<20,MODELS[0])
    inventory,bodies=feature_bodies(text,model)
    flags=json.loads(read(args.flag_archive/"report.json",1<<20,FLAGS))
    modules,definitions=flag_code(args.packet,model)
    for name,body in modules.items():
        check(read(args.flag_archive/(name+".lean"),1<<20)==body.encode(),"changed flag input "+name)
    dim,raw=dimensions.pinned(args.dimensions,dimensions.REPORT)
    deps={k:raw[k+".lean"].decode() for k in ("ExecutionOperands","ExecutionDimensions","DimensionRows")}
    check(dim["logs"].keys()==deps.keys(),"unexpected dimension logs")
    files=dict(FeatureBank=(HERE/"FeatureBank.lean").read_text(),
               FeatureConfig=flag("config",inventory).decode(),
               FeatureDimensions=(HERE/"FeatureDimensions.lean").read_text())
    if args.archive:
        check(not (args.checked or args.lean_bin),"unexpected proof arguments")
        stored=read(args.archive/"report.json",1<<20,FEATURES)
        for name,body in files.items():
            check(read(args.archive/(name+".lean"),1<<20)==body.encode(),"different feature proof "+name)
        logs=json.loads(stored)["logs"]
    else:
        check(args.lean_bin,"provide --lean-bin")
        parent,prior=verified_retry(args.packet,args.arm)
        logs=checked_modules(args.lean_bin.resolve(),args.checked,parent,prior,modules|deps|files)
        for name,log in (flags["logs"]|dim["logs"]).items():
            check(log==logs.pop(name),"parent build changed "+name)
    count=audit.verified(files,logs)
    bundle=dict(parent=FLAGS,dimensions=dimensions.REPORT,model=MODELS[0],dimension_model=dim["model"],
                flags=flags,flag_modules=modules,definitions=definitions,modules=files,logs=logs,conclusions=count)
    result=flag("feature-report",bundle,inventory,bodies)
    if args.archive:
        check(result==stored,"changed feature records")
        print("Matched 258 feature slots, 168 wrappers, 21 proof checks and 955 edits offline.")
        return
    args.out.mkdir()
    for name,body in files.items():
        (args.out/(name+".lean")).write_text(body)
    (args.out/"report.json").write_bytes(result)
    print(count,digest(result))


MODEL,OBJECT=MODELS[0],OBJECTS[0]
FEATURE_TRIALS="025d3810021516d64c1ae6114ac4f67562bd1362f861c1b7ad3ddae306f26598"
SHIFT_BASE = "d5770a018f6fe7b4dae2eea68c1bbd807b1f3176009d91df33adc9f442bacb52"
SHIFT_FIXED = "6039a7dea71d6d06f95578187aa64555a515c1330c98d05a770eefe6370a331f"


def shift_runtime(mode,source):
    from operand_proofs import run_checker
    check(reset.NEW_RUNTIME["sail.c"]==SHIFT_BASE,"different Sail release")
    return run_checker("reconciliation/a32_runtime",[mode],[source])


def library(packet):
    with TemporaryDirectory() as tmp:
        root = Path(tmp)/"lib"
        gen.stage_library(packet/"inputs/releases/sail-0.19.tbz",root)
        return {name:reset.checked(root/name,pin) for name,pin in reset.NEW_RUNTIME.items()}


def link(files,obj,gmp,clang,driver,inputs,*,features=False,repaired=False):
    check(gen.file_sha(obj)==OBJECT,"wrong Arm object")
    with TemporaryDirectory() as tmp:
        root = Path(tmp).resolve()
        for name,pin in reset.NEW_RUNTIME.items():
            raw = files[name]
            check(digest(raw)==pin,"different runtime file "+name)
            if name=="sail.c" and repaired:
                raw = shift_runtime("repair",raw)
            (root/name).write_bytes(raw)
        # Keep the original basenames and object order for both builds.
        name = "features" if features else "trial"
        (root/(name+".c")).write_bytes(driver)
        exe = root/name
        subprocess.run([clang,"-Wl,-reproducible","-O0","-DHAVE_SETCONFIG","-I",gmp/"include",
                        name+".c","elf.c","rts.c","sail.c","sail_failure.c","sail_config.c","cJSON.c",
                        obj.resolve(),"-L",gmp/"lib","-lgmp","-lz","-o",exe],cwd=root,check=True)
        result = subprocess.run([exe],input=inputs,cwd=root,timeout=120,capture_output=True,check=True)
        check(not result.stderr,"unexpected native diagnostics")
        return result.stdout,gen.file_sha(exe)


def run(packet,obj,gmp,clang,driver,inputs):
    return link(library(packet),obj,gmp,clang,driver,inputs,features=True)



def run_feature_trials(args):
    root=args.packet/"inputs/new/arm-v9.4-a"
    pins=dict(gen.arm_info(root, "new")["inputs"])
    sources=[read(root/name,12<<20,pins[name]) for name in ("src/v8_base.sail","src/reset.sail")]
    model=read(args.arm/"compiler/fixed/arm-v9.4-a/c/armv9.c",512<<20,MODEL)
    setup=flag("interface",*sources,model,(HERE/"feature_vector.c").read_bytes())
    inventory,driver=setup.split(b"\0",1)
    inputs=flag("samples",inventory)
    if args.archive:
        previous=json.loads(read(args.archive/"report.json",1<<20,FEATURE_TRIALS))
        actual=read(args.archive/"observed.bin",1<<20)
        program=previous["program"]
    else:
        check(args.object and args.gmp,"supply --object --gmp")
        actual,program=run(args.packet,args.object,args.gmp.resolve(),args.clang.resolve(),driver,inputs)
    meta=dict(model=MODEL,object=OBJECT,program=program)
    report=flag("vector-report",meta,inventory,driver,actual)
    data={"features.c":driver,"observed.bin":actual,"inputs.bin":inputs,"report.json":report}
    if args.archive:
        for name,body in data.items():
            check(read(args.archive/name,1<<20)==body,"changed "+name)
    else:
        args.out.mkdir(parents=True,exist_ok=False)
        for name,body in data.items():
            (args.out/name).write_bytes(body)
    print("Matched 1,040 feature assignments and two default states.",json.loads(report)["lookups"],digest(report))


REGISTER_PIN="6a625b28a16f6a46d3e51379728f9748ea71b784b95bc50d0dcddab402dd94ed"
REGISTER_BUILDS=(*BUILDS,"stock")
REGISTER_OBJECTS=(*OBJECTS,"52a08918ca7be01d4b5d84300778d276e74c75b5e55900aa24976f8e76798d60")
REGISTER_MODELS=(*MODELS,"ab457ba8338739e152a52cc057c2b1f256776736fba93196a8bc6d40ac839748")


def registers(mode,*items):
    return audit.invoke("register_fields",[mode],*items)


def register_inputs(packet,arm):
    root=packet/"inputs/new/arm-v9.4-a"
    files=gen.arm_info(root, "new")["inputs"]
    fields=registers("source",b"\n".join(read(root/name,12<<20,pin) for name,pin in files))
    with TemporaryDirectory() as tmp:
        lib=Path(tmp)/"lib"
        gen.stage_library(packet/"inputs/releases/sail-0.19.tbz",lib)
        runtime=read(lib/"sail.c",1<<20,"d5770a018f6fe7b4dae2eea68c1bbd807b1f3176009d91df33adc9f442bacb52")
    metadata=dict(runtime=registers("runtime",runtime).decode(),models={},controls={})
    layouts={}
    for kind,pin in zip(REGISTER_BUILDS,REGISTER_MODELS,strict=True):
        path=(packet/"toolchain/arm-v9.4-a/armv9.c" if kind=="stock" else
              arm/"compiler"/kind/"arm-v9.4-a/c/armv9.c")
        mode="control" if kind=="no-fold" else "fixed"
        layouts[kind],info,edits=json.loads(registers(mode,read(path,512<<20,pin),fields))
        metadata["models"][kind]=info
        metadata["controls"][kind]=edits
        print(kind,info["widths"],info["lifecycle"]["scratch"],flush=True)
    registers("compare",*(layouts[k] for k in REGISTER_BUILDS))
    names=("RegisterSequence","RegisterRoundTrip","RegisterLifetime",
           "RegisterCell","RegisterSlice","RegisterAccess")
    modules={k:read(HERE/(k+".lean"),1<<20).decode() for k in names}
    modules["RegisterTable"]=registers("table",layouts["no-fold"]).decode()
    return layouts,metadata,modules


def register_call(args,obj,pin,rows,harness):
    check(gen.file_sha(obj)==pin,"wrong register object")
    gmp=args.gmp.resolve()
    with TemporaryDirectory() as tmp:
        work=Path(tmp).resolve()
        gen.stage_library(args.packet/"inputs/releases/sail-0.19.tbz",work/"lib")
        for name,sha in reset.NEW_RUNTIME.items():
            (work/name).write_bytes(reset.checked(work/"lib"/name,sha))
        (work/"fields.c").write_bytes(registers("driver",rows,harness))
        command=[args.clang,"-O0","-DHAVE_SETCONFIG","-I",gmp/"include","fields.c","elf.c","rts.c",
                 "sail.c","sail_failure.c","sail_config.c","cJSON.c",obj.resolve(),"-L",gmp/"lib",
                 "-lgmp","-lz","-o","fields"]
        subprocess.run(command,cwd=work,check=True)
        exe=work/"fields"
        check(gen.file_sha(obj)==pin,"register object changed during the link")
        cp=subprocess.run([exe],cwd=work,input=registers("inputs",rows),
                          capture_output=True,timeout=120,check=True)
        check(not cp.stderr,"unexpected register diagnostics")
        return dict(object=pin,program=gen.file_sha(exe)),cp.stdout


def run_registers(args):
    layouts,bundle,modules=register_inputs(args.packet,args.arm)
    harness=read(HERE/"register_fields/register_trial.c.in",1<<20)
    if args.archive:
        stored=read(args.archive/"report.json",8<<20,REGISTER_PIN)
        saved=json.loads(stored)
        logs=saved["logs"]
        for k,text in modules.items():
            check(read(args.archive/(k+".lean"),1<<20)==text.encode(),"changed theorem input")
    else:
        check(args.lean_bin and args.objects and args.gmp,"supply --lean-bin, --objects and --gmp")
        args.out.mkdir()
    native_runs={}
    for i,(kind,pin) in enumerate(zip(REGISTER_BUILDS,REGISTER_OBJECTS,strict=True)):
        if args.archive:
            meta={k:saved["native"][kind][k] for k in ("object","program")}
            observed=read(args.archive/(kind+".bin"),8<<20)
        else:
            meta,observed=register_call(args,args.objects[i],pin,layouts[kind],harness)
        result=registers("observed",layouts[kind],harness,observed,meta,pin.encode())
        native_runs[kind]=json.loads(result)
        if not args.archive:
            (args.out/(kind+".bin")).write_bytes(observed)
            print(kind,native_runs[kind]["trials"],"matched",flush=True)
    if not args.archive:
        with TemporaryDirectory() as tmp:
            logs=audit.replay(modules,Path(tmp).resolve()/"proof",args.lean_bin.resolve(),args.jobs)
    bundle.update(native=native_runs,modules=modules,logs=logs,proof_checks=audit.verified(modules,logs))
    report=registers("report",bundle)
    if args.archive:
        check(stored==report,"changed register evidence")
        print("Matched 1,959 distinct helpers, 659,094 native calls and 23 proof checks offline.")
        return
    for k,text in modules.items():
        (args.out/(k+".lean")).write_bytes(text.encode())
    (args.out/"report.json").write_bytes(report)
    print(bundle["controls"],"register report",digest(report))


MATRICES = {
    "fixed": "55b916d796a6f229cf9636030a833c50aa13ccc7bbbc5f36c06c57540770cb14",
    "no-fold": "389fe556f0491e9036cf65ba72cbc38ed706315603e5d5881d24e8b8275cde92",
}


class Unfolded(top_variant_reader.PatchedLower):
    """The stock no-fold build retains dynamic zero/undefined bit constructors."""

    def bind(self, s, x, cont, thrown):
        if x[:2] in (("call", "UNDEFINED:lbits"), ("call", "zZeros")):
            dst, n = (self.pure(s, a) for a in x[2])
            key = dst[1]
            check(dst[0] == "ref" and s.types.get(key) == "lbits" and s.env[key] == top_lower.UNSET
                    and n in (top_lower.lit(4), top_lower.lit(16), top_lower.lit(32)), "zero bits constructor")
            s.store(key, ("bits", n[1], top_lower.lit(0)))
            return cont(s, top_lower.NULL)
        return super().bind(s, x, cont, thrown)


def condition_tree(name, text):
    return Unfolded(top_reader.parse(name, text, True, top_lower.ABI[name])).run()


def read_getters(c, model, index):
    projected = dict(c)
    helpers = {}
    if "zAArch32_CurrentCond(UNIT)" in c["ConditionPassed"]:
        name = "zAArch32_CurrentCond"
        body = model[index[name]].decode()
        top_variant_reader.getter(body, name, "z__currentCond")
        check(c["ConditionPassed"].count(name) == 1, "ambiguous getter call")
        projected["ConditionPassed"] = c["ConditionPassed"].replace(name+"(UNIT)", "z__currentCond")
        helpers[name] = body
    if any("zZeros(" in c[name] for name in thumb_gate.WRAPPERS):
        body = model[index["zZeros"]].decode()
        check(re.fullmatch(
            r"voidzZeros\(lbits\*(zcbz3\d+),sail_intzn\)\{__label__[a-z_0-9,]+;"
            r"zeros\(\(\*\(&\1\)\),zn\);end_function_\d+:;goto(end_function_\d+);"
            r"end_block_exception_\d+:;goto\2;\2:;\}", thumb_gate.compact(body)), "zero bit helper")
        helpers["zZeros"] = body
    return projected, helpers


def condition_inputs(packet, prior, model):
    """Read both open trees independently before the finite native comparisons."""
    import dispatch_archive as archive
    import thumb_condition as condition
    saved = read(prior/"report.json", 4 << 20, archive.CONDITION)
    files = json.loads(saved)["files"]
    archive.reader_files("dispatch", prior, files)
    condition.checked(condition.HERE/"thumb_condition.c", files["thumb_condition.c"])
    bindings = condition.checked(prior/"bindings.json", files["bindings.json"])
    rows = condition.checked(prior/"observations.txt", condition.OBSERVED)
    arm = packet/"inputs/new/arm-v9.4-a/src"
    fetch, base, instr = (condition.checked(arm/name, condition.ARM_INPUTS[name]).decode()
                          for name in ("fetch.sail", "v8_base.sail", "instrs32.sail"))
    index = condition.c_index(model)
    c = {name: model[index["z"+name]].decode() for name in thumb_gate.C_NAMES}
    projected, helpers = read_getters(c, model, index)
    source = {k: thumb_gate.lower(k, thumb_gate.source(fetch, k), False)[0] for k in thumb_gate.WRAPPERS}
    emitted = {k: condition_tree(k, c[k]) for k in thumb_gate.WRAPPERS}
    tree = condition_tree("__InstructionExecute", c["__InstructionExecute"])
    tables = thumb_gate.values(fetch, base, instr, projected)
    fields = thumb_gate.dispatch(instr, c["__DecodeT16"])
    return saved, bindings, dict(c=c, helpers=helpers, source=source, emitted=emitted,
        links=thumb_gate.links(tree), selection=dict(tables=tables, dispatch=fields),
        certificate=condition.certificate(tables, rows))


def run_matrix(args):
    import compiler_execution as compiler
    import thumb_condition as condition
    root = args.archive or args.native
    out = root/"condition" if args.archive else args.out
    previous = (args.packet/"native/continuous/build.json").read_bytes()
    build = (root/"build.json").read_bytes()
    inputs = json.loads(build)["inputs"]
    sha = inputs["armv9.c"]
    compiler.view("prepare", previous, inputs, variant=(args.profile, sha))
    path = root/("arm-v9.4-a/c/armv9.c" if args.archive else "native/armv9.c")
    model = condition.checked(path, sha)
    prior, bindings, actual = condition_inputs(args.packet, args.condition, model)
    if args.archive:
        actual["abi"] = condition.abi(model)
        expected = condition.checked(out/"report.json", MATRICES[args.profile])
    else:
        out.mkdir(parents=True)
        job = root/"native"
        actual["runtime"] = condition.record(model, job/"armv9.o", job/"lib", args.gmp.resolve(),
                                             args.clang.resolve(), out)
        expected = b"null"
    rows = condition.checked(out/"observations.txt", condition.OBSERVED)
    report = audit.invoke("wrapper_records", ["matrix", args.profile], prior, bindings, actual,
                          build, rows, (out/"thumb_abi.h").read_bytes(), model, expected)
    if not args.archive:
        condition.write_json(out/"report.json", json.loads(report))
    print(args.profile, "matched all 224 condition rows and both predicate tables.",
          gen.file_sha(out/"report.json"))


def main():
    p=argparse.ArgumentParser(description=__doc__)
    task=p.add_mutually_exclusive_group()
    task.add_argument("--matrix",action="store_true",help="replay T16 conditions under each compiler")
    task.add_argument("--edges",action="store_true",help="check the source and generated execution calls")
    task.add_argument("--feature-trials",action="store_true",help="observe feature registers and vector initialization")
    task.add_argument("--feature-bank",action="store_true",help="check feature wrappers and vector storage")
    task.add_argument("--flags",action="store_true",help="follow AXFLAG, CFINV and XAFLAG")
    task.add_argument("--registers",action="store_true",help="check register accessors and scratch lifetimes")
    task.add_argument("--barriers",action="store_true",help="follow the DMB and DSB encodings")
    task.add_argument("--calls",action="store_true",help="compose the thirty terminal decoders")
    task.add_argument("--retry",action="store_true",help="validate the retry traces")
    p.add_argument("--packet",type=Path,required=True)
    p.add_argument("--native",type=Path)
    p.add_argument("--condition",type=Path)
    p.add_argument("--profile",choices=MATRICES)
    p.add_argument("--arm",type=Path)
    p.add_argument("--model",type=Path)
    p.add_argument("--formals",type=Path)
    mode=p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--archive",type=Path)
    mode.add_argument("--out",type=Path)
    p.add_argument("--object",type=Path)
    p.add_argument("--objects",type=Path,nargs="+",metavar="OBJECT")
    p.add_argument("--lean-bin",type=Path)
    p.add_argument("--clang",type=Path,default=Path("/usr/bin/clang"))
    p.add_argument("--gmp",type=Path)
    p.add_argument("--jobs",type=int,choices=range(1,6),default=2)
    p.add_argument("--flag-archive",type=Path)
    p.add_argument("--dimensions",type=Path)
    p.add_argument("--checked",type=Path,help="trust the local parent objects of a completed build")
    args=p.parse_args()
    if args.objects and len(args.objects)!=(3 if args.registers else 2):
        p.error("supply --objects FIXED NO_FOLD and add STOCK for --registers")
    if args.matrix:
        if not args.condition or not args.profile:
            p.error("--matrix requires --condition and --profile")
        if args.archive and args.native:
            p.error("use one of --archive or --native")
        if args.out and not (args.native and args.gmp):
            p.error("supply --native and --gmp with --out")
        return run_matrix(args)
    if args.edges:
        if not (args.model and args.formals):
            p.error("--edges requires --model and --formals")
        return run_edges(args)
    if not args.arm:
        p.error("supply --arm")
    if args.registers:
        return run_registers(args)
    if args.feature_trials:
        return run_feature_trials(args)
    if args.feature_bank:
        return run_feature_bank(args)
    if args.flags:
        return run_flags(args)
    if args.barriers:
        return run_barriers(args)
    if args.calls or args.retry:
        return proofs(args)
    model,obj,rows,files,base,source=inputs(args.packet,args.arm)
    if args.archive:
        report=json.loads(read(args.archive/"report.json",1<<20,PIN))
        log=report["log"]
        meta=report["build"]
        payload=read(args.archive/"observed.json",2<<20)
        check(read(args.archive/"TerminalBoot.lean",1<<20)==source.encode(),"wrong boot cases")
    else:
        check(args.object and args.gmp and args.lean_bin and gen.file_sha(args.object)==obj,
              "supply --gmp, --lean-bin and the matching --object")
        with TemporaryDirectory() as tmp:
            work=Path(tmp).resolve()
            meta=build(args.packet,model,args.object.resolve(),work/"build",args.gmp.resolve(),args.clang)
            data=run_terminal(work/"build",rows)
            print(json.loads(native("inspect",rows,data)),flush=True)
            gen.write(work/"observed.json",data)
            payload=(work/"observed.json").read_bytes()
            outputs=audit.replay(files|{"TerminalBoot":source},work/"proof",args.lean_bin.resolve(),args.jobs)
            log=outputs.pop("TerminalBoot")
            check(outputs==base,"different parent results")
    check(meta==dict(model=digest(model),object=obj,driver=digest(driver().encode()),
          header=digest(reset.abi(model).encode()),program=meta["program"]),"wrong build")
    native("boot-claims",source.encode(),log.encode())
    result=dict(dispatch=audit.REPORT,terminal=CALLS,build=meta,
                log=log,examples=rows,observations=digest(payload),module=digest(source.encode()),
                totals=json.loads(native("inspect",rows,payload)))
    if args.archive:
        check(result==report,"changed terminal boot audit")
        print("Matched 435 reset trials and 48 selections. No program execution.")
        return
    args.out.mkdir()
    (args.out/"observed.json").write_bytes(payload)
    (args.out/"TerminalBoot.lean").write_text(source)
    gen.write(args.out/"report.json",result)
    print(gen.file_sha(args.out/"report.json"))


if __name__=="__main__":
    main()
