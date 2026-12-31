"""Native reset-to-conversion and AdvSIMD observations for both integrated Arm objects."""
import argparse
from dataclasses import asdict, dataclass
import itertools
import json
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

import dispatch_audit as audit
import integrated_build as build
from integrated_build import Policy as policy
import operand_proofs as proof
import thumb_reset
from operand_proofs import abi, check, read


REPORT = "c2bb72ec4572346e74f95cbdaecde21e961e91889992bc9c86c5fe28d2945df9"
STATE = struct.Struct("<111Q")
HEADER = """#include "sail.h"
#include "rts.h"
#include <stdio.h>
#include <stdlib.h>
"""

DRIVER = r"""
static void observe(void) {
    if (have_exception || !mpz_fits_ulong_p(zSEE) || z_Z.len != 32) exit(21);
    struct zProcState p = zPSTATE;
    uint64_t state[] = {
        z_PC, z__ThisInstr, mpz_get_ui(zSEE), p.zN*8 + p.zZ*4 + p.zC*2 + p.zV,
        p.zEL, p.zSP, p.znRW, zESR_EL3.zbits, zFAR_EL3, zELR_EL3,
        zSPSR_EL3.zbits, zFPCR.zbits, zFPSR.zbits, zCPTR_EL3.zbits,
        zHaveAltFP(UNIT), zHaveFJCVTZSExt(UNIT),
        REGS
    };
    uint64_t simd[64];
    for (unsigned j=0;j<32;j++) {
        lbits v=z_Z.data[j];
        if (v.len<128 || mpz_sgn(*v.bits)<0 || mpz_sizeinbase(*v.bits,2)>128) exit(22);
        simd[2*j] = mpz_getlimbn(*v.bits,0);
        simd[2*j+1] = mpz_getlimbn(*v.bits,1);
    }
    if (fwrite(state,sizeof state,1,stdout)!=1 || fwrite(simd,sizeof simd,1,stdout)!=1) exit(23);
}
int main(void) {
    _Static_assert(GMP_NUMB_BITS==64, "expected 64-bit GMP limbs");
    uint32_t n,code[512];
    if (fread(&n,4,1,stdin)!=1 || n==0 || n>512 ||
        fread(code,4,n,stdin)!=n || fgetc(stdin)!=EOF || ferror(stdin)) return 24;
    model_init();
    z__InitSystem(UNIT);
    for (unsigned i=0;i<n;i++)
        for (unsigned j=0;j<4;j++) write_mem(4*i+j,(code[i]>>(8*j))&255);
    observe();
    for (unsigned i=0;i<n;i++) { zstep_model(UNIT); observe(); }
    model_fini();
    return fflush(stdout)!=0;
}
"""


def driver(model):
    decl = ["uint64_t zR"+str(i)+";" for i in range(2,31)]
    decl += ["zz5vecz8z5bvz9 z_Z;","bool zHaveAltFP(unit);","bool zHaveFJCVTZSExt(unit);"]
    layout = ["struct zz5vecz8z5bvz9 {\n  size_t len;\n  lbits *data;\n};\n"
              "typedef struct zz5vecz8z5bvz9 zz5vecz8z5bvz9;"]
    for name in ("FPCR","FPSR","CPTR_EL3"):
        layout.append("struct z"+name+"_Type {uint64_t zbits;};")
        decl.append("struct z"+name+"_Type z"+name+";")
    for text in decl+layout:
        check(("\n"+text+"\n").encode() in model,"conversion observation ABI "+text)
    check(b"COPY(lbits)(rop, op.data[m]);" in model,"vector slot order")
    source = HEADER+thumb_reset.abi(model)+"\n".join(layout)+"\n"
    source += "".join("extern "+s+"\n" for s in decl)
    return (source+DRIVER.replace("REGS",", ".join("zR"+str(i) for i in range(31)))).encode()


def words(code):
    return struct.pack("<"+"I"*(len(code)+1),len(code),*code)


def unpack(raw):
    return struct.unpack_from(f"<{len(raw)//4-1}I",raw,4)


def invoke(exe,raw):
    p = subprocess.run([exe],input=raw,capture_output=True,timeout=15)
    check(not p.returncode and not p.stderr,f"conversion trial exit {p.returncode} {p.stderr[:180]!r}")
    return p.stdout

LINKS = ("e48378e8e9502653773b4008e8e95043a24a5c115fdc8c53e72fc706a0010f85",
         "7ac8eb7785c427225a9688b2af6d5379d8d01f8df85e24eb1f5ad33affdc7d12")
ANSWER = struct.Struct("<QB")


@dataclass(frozen=True)
class Table:
    clauses: bytes
    forms: list


DECODER = Path(__file__).with_name("conversion_decoder")
DECODER_PLAN = read(DECODER/"profile.json",16384,"13a666624cc2f60e8ffef143419ef475e9b0a80a46c4b3cad426393ed405cc77")
CONVERSION = json.loads(DECODER_PLAN)


def conversion_reader(mode,*inputs):
    return proof.run_checker("reconciliation/conversion_decoder",[mode],[DECODER_PLAN,*inputs])


def conversion_masks(packet,arm):
    root = packet/"inputs/new/arm-v9.4-a"
    pins = dict(abi.source.pin.arm(root,"new")[0]["inputs"])
    src = read(root/"src/instrs64.sail",12<<20,pins["src/instrs64.sail"])
    _,sail = policy.source(packet)
    _,sites = proof.pinned(arm/"compiler/execution-formals",abi.REPORT)
    group = CONVERSION["group"]
    groups,misses,roots = audit.read_source(root)
    rows = proof.serialized([roots["A64"],[asdict(x) for x in groups[group]],misses[group]])
    masks = conversion_reader("clauses",sites["sites.json"],src,sail.encode(),
                              read(DECODER/"Clause.sail.in",65536),rows)
    return json.loads(masks),sail,rows


def conversion_bindings(a,model,masks,sail,rows):
    import effect_graph
    expected = CONVERSION["policy"],CONVERSION["execution"],CONVERSION["abi"]
    check(expected==(policy.REPORT,effect_graph.VALUE_REPORT,abi.REPORT),"different conversion parents")
    _,data = proof.pinned(a.effects/"values",effect_graph.VALUE_REPORT)
    tree = proof.serialized(json.loads(data["targets.json"])[CONVERSION["target"]])
    spans = abi.census.index(model)
    def dispatch(name):
        return audit.dispatch_unit(name,model[spans["z__Decode"+name]])
    roots,last = dispatch("A64")
    clauses,miss = dispatch(CONVERSION["group"])
    generated = proof.serialized([audit.converted_routes(roots),[asdict(r) for r in audit.converted(clauses)],miss,last])
    names = [abi.encode(key) for _,key,_,_ in masks]+[abi.encode(k) for k in CONVERSION["helpers"]]
    code = model.decode()
    enums = [abi.compare_enum(k,sail,code) for k in ("FPConvOp","FPRounding")]
    conversion_reader("bindings",proof.serialized(masks),sail.encode(),rows,generated,
                      definitions(model,spans,names),proof.serialized(enums),tree)


def conversion_probe(a,source,runtime,main,inputs):
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        for name,blob in runtime.items():
            (folder/name).write_bytes(blob)
        (folder/"armv9.c").write_bytes(source)
        (folder/"main.c").write_bytes(main)
        cc = ["/usr/bin/clang","-I",a.gmp.resolve()/"include","-DHAVE_SETCONFIG","-O0"]
        subprocess.run([*cc,"-Dmain=armv9main","-w","-c","armv9.c"],cwd=folder,check=True)
        subprocess.run([*cc,"-Wl,-reproducible","armv9.o","main.c",*build.SOURCES,
                        "-L",a.gmp.resolve()/"lib","-lgmp","-lz","-o","trial"],cwd=folder,check=True)
        exe = folder/"trial"
        read(exe,128<<20,CONVERSION["executable"])
        run = subprocess.run([exe],input=inputs,check=True,capture_output=True,cwd=folder,timeout=240)
        check(not run.stderr,"unexpected observer diagnostic")
        return run.stdout


def decoder_receipt(a):
    model,runtime,_,_ = policy.inputs(a.packet,a.arm)
    probe = read(DECODER/"probe.h",65536)
    driver = read(DECODER/"main.h",65536)
    main = read(DECODER/"main.c",65536)
    source = conversion_reader("instrument",model,probe,driver)
    check(proof.digest(source)==CONVERSION["probe"],"wrong observer model")
    masks,sail,rows = conversion_masks(a.packet,a.arm)
    conversion_bindings(a,model,masks,sail,rows)
    inputs = conversion_reader("requests",proof.serialized(masks))
    if a.out:
        check(a.gmp and a.lean_bin,"provide --gmp and --lean-bin")
        observed = conversion_probe(a,source,runtime,main,inputs)
    else:
        observed = read(a.archive/"observed.bin",1<<16)
    template = read(DECODER/"FloatRows.lean.in",65536)
    header,module = conversion_reader("observations",proof.serialized(masks),observed,template).split(b"\n",1)
    reached,report = json.loads(header)
    blobs = {"probe.h":probe,"main.h":driver,"main.c":main,"inputs.bin":inputs,"observed.bin":observed}
    files = dict(IntegratedFloat=(proof.HERE/"IntegratedFloat.lean").read_text(),FloatRows=module.decode())
    print(report["coverage"],len(reached),"reached static calls",flush=True)
    proof.seal(a,CONVERSION["report"],files,dict(masks=masks,reached=reached),report,
               CONVERSION["imports"],CONVERSION["controls"],blobs)


def native(mode,*inputs):
    return proof.run_checker("reconciliation/float_trials",[mode],inputs)


def forms(packet,arm):
    clauses = proof.serialized([[tag,name,mask] for tag,name,mask,_ in conversion_masks(packet,arm)[0]])
    return Table(clauses,json.loads(native("forms",clauses)))


def programs(table):
    data = native("programs",table.clauses)
    at = 0
    while at<len(data):
        length = data[at]
        at += 1
        name = data[at:at+length].decode("ascii")
        at += length
        n, = struct.unpack_from("<I",data,at)
        end = at+4+4*n
        check(0<n<=512 and end<=len(data),"bad conversion program")
        yield name,data[at:end]
        at = end


def predictions(table,batch):
    commands = b"".join(struct.pack("<I",name=="binary16")+raw for name,raw in batch)
    data = native("predict",table.clauses,commands)
    at = 0
    for name,raw in batch:
        meta,states,answers = struct.unpack_from("<3Q",data,at)
        at += 24
        begin = at+meta
        end = begin+states
        check(states==STATE.size*(len(raw)//4) and answers%ANSWER.size==0 and
              end+answers<=len(data),"bad conversion observations")
        stats = Counter(programs=1,snapshots=len(raw)//4)
        stats.update(json.loads(data[at:begin]))
        yield name,raw,stats,data[begin:end],data[end:end+answers]
        at = end+answers
    check(at==len(data),"extra conversion observations")


def compare(data,actual,code):
    if data==actual:
        return
    check(len(data)==len(actual),"different state trace length")
    for j,(want,got) in enumerate(zip(STATE.iter_unpack(data),STATE.iter_unpack(actual),strict=True)):
        if want!=got:
            changes = [(i,hex(x),hex(y)) for i,(x,y) in enumerate(zip(want,got,strict=True)) if x!=y]
            raise ValueError(f"FP step {j} {hex(code[j-1]) if j else 'reset'} "
                             f"state slots (index, expected, observed) {changes[:4]}")
    raise ValueError("unaccounted snapshot bytes")


def collect(table,binaries=(),scheduler=map):
    # Bound pending trace bytes even when the executor finishes out of order.
    suites = programs(table)
    counters = {"boundary":Counter(),"binary16":Counter()}
    inputs,results = bytearray(),bytearray()
    index = []
    def run(test):
        name,raw,stats,data,answers = test
        for binary in binaries:
            observed = invoke(binary,raw)
            if data!=observed:
                compare(data,observed,unpack(raw))
            data = observed
        return name,stats,raw,answers,proof.digest(data)
    while batch:=list(itertools.islice(suites,64)):
        for name,counts,raw,answers,observations in scheduler(run,predictions(table,batch)):
            counters["binary16" if name=="binary16" else "boundary"].update(counts)
            index.append((name,len(inputs),len(raw),len(results),len(answers),observations))
            inputs.extend(raw)
            results.extend(answers)
        if len(index)%1024==0:
            print("FP programs",len(index),flush=True)
    check(len(results)==(1<<16)*20*ANSWER.size,"wrong binary16 sweep")
    check(counters["binary16"]["to_int"]==20<<16,"missing half conversions")
    return counters,index,{"programs.bin":bytes(inputs),"answers.bin":bytes(results)}


def paired_links(a,temp,model,lib,changed,source):
    if a.archive:
        return []
    fresh,files,obj = build.load(a.build)
    check(fresh==model and files==lib,"wrong integrated build")
    second = policy.verify_folder(a.policy_build,changed,lib)
    binaries = []
    for i,raw in enumerate((obj,second)):
        folder = temp/str(i)
        folder.mkdir()
        exe = build.link(folder,a.gmp,source,raw,lib,policy=bool(i))
        check(proof.digest(exe.read_bytes())==LINKS[i],"wrong float link")
        binaries.append(exe)
    return binaries


FALSE = [
    "fromMagnitude .nearestEven false 2 1 2 = 3",
    "fromMagnitude .nearestEven true 3 1 2 = -3",
    "fromMagnitude .nearestAway true 2 1 2 = -2",
    "fromMagnitude .positive true 2 3 4 = -3",
    "fromMagnitude .negative true 2 1 4 = -2",
    "fromMagnitude .zero true 0 3 4 = -1",
    "BitVec.ofInt 32 (2^32 + 7) = 0",
    "BitVec.ofInt 32 (-2^32 - 7) = 7"]


def binary16_check(table,data):
    return int(native("binary16",table.clauses,data))


def reject_controls(table):
    case = next(test for test in programs(table) if test[0]=="disabled")
    (_,raw,_,expected,_), = predictions(table,[case])
    code = unpack(raw)
    slots = [0,2,3,7,10,11,12,46,47,110]
    for slot in slots:
        bad = bytearray(expected)
        bad[-STATE.size+8*slot] ^= 4
        try:
            compare(expected,bad,code)
        except ValueError as exc:
            check(f"({slot}, " in str(exc),"wrong snapshot rejection")
        else:
            raise ValueError("accepted corrupted slot "+str(slot))
    return slots


def recorded_oracles():
    """Keep the producer identities in the archived receipts and check the replacement sources."""
    plan = (proof.HERE / "simd_trials/oracles.json").read_bytes()
    return json.loads(proof.run_checker("reconciliation/simd_trials", ["oracles"],
                                        [plan], trailing=[proof.HERE.parents[2]]))


def receipt(a,c,table,observations):
    counters,index,blobs = observations
    totals = counters["boundary"]+counters["binary16"]
    counts = Counter(form["op"] for form in table.forms if form["valid"])
    check(counts=={"js":1,"to_fp":12,"to_int":60,"mov_to_fp":5,"mov_to_int":5},"legal forms")
    check(totals["CPTR_EL3 trap"]==83 and totals["bad encoding"]==92,"trap count")
    report = dict(combined=build.REPORT,policy=policy.REPORT,decoder_body=CONVERSION["body"],
                  objects=[build.OBJECT,policy.OBJECT],links=LINKS,legal=counts,counts=counters,
                  binary16_check=binary16_check(table,blobs["answers.bin"]),
                  rejected_slots=reject_controls(table),
                  oracle=recorded_oracles()["integrated_float_reference"])
    blobs["driver.c"] = c
    print("Float",totals["programs"],"programs",totals["steps"],"steps",
          totals["snapshots"],"snapshots per build",flush=True)
    module = "IntegratedFloatRounding"
    files = {module:(proof.HERE/(module+".lean")).read_text()}
    imports = "import "+module+"\nopen NiuePay.IntegratedFloatRounding"
    proof.seal(a,REPORT,files,dict(forms=table.forms,traces=index),report,imports,FALSE,blobs)


SELECTORS = "reconciliation/vector_selectors"
SIMD = "reconciliation/simd_trials"
PROFILE = Path(__file__).with_name("vector_replay").joinpath("profile.json").read_bytes()
VECTOR = json.loads(PROFILE)


def vector_reader(mode,*inputs):
    return proof.run_checker("reconciliation/vector_replay",[mode],[PROFILE,*inputs])


@dataclass(frozen=True)
class VectorSelection:
    bindings: list
    tags: dict
    rows: bytes
    opcodes: bytes
    forms: list
    rejected: list


def definitions(model, spans, names):
    return proof.serialized({key:model[spans[key]].decode() for key in names if key in spans})


def vector_selection(packet, arm, model):
    group = VECTOR["group"]
    _, archive = proof.pinned(arm/"compiler/execution-formals", abi.REPORT)
    groups, misses, roots = audit.read_source(packet/"inputs/new/arm-v9.4-a")
    spans = abi.census.index(model)

    def rows(key):
        return audit.dispatch_unit(key, model[spans["z__Decode"+key]])

    emitted, miss = rows(group)
    routes, _ = rows("A64")
    dispatch = dict(source=[asdict(r) for r in groups[group]], expected=misses[group],
                    emitted=[asdict(r) for r in audit.converted(emitted)], miss=miss,
                    roots=roots["A64"], routes=audit.converted_routes(routes))
    records = json.loads(archive["sites.json"])
    names = {r.target for r in groups[group]}
    targets = {records[k]["target"] for k in names if records.get(k)}
    data = proof.run_checker(SELECTORS, ["select"], [
        proof.serialized(dispatch), archive["sites.json"], definitions(model, spans, names | targets)])
    doc,opcodes = vector_reader("select",data).split(b"\n",1)
    bindings,tags,rows = json.loads(doc)
    encoded = proof.serialized(rows)
    legal,reserved = json.loads(proof.run_checker(SIMD,["forms"],[encoded]))
    return VectorSelection(bindings,tags,encoded,opcodes,legal,reserved)


def vector_bind(packet, model, sites):
    base = packet/"inputs/new/arm-v9.4-a"
    pin = dict(abi.source.pin.arm(base,"new")[0]["inputs"])["src/instrs64.sail"]
    source = read(base/"src/instrs64.sail", 12<<20, pin)
    names = set(VECTOR["converters"]) | {row["inner"] for row in sites}
    bodies = definitions(model, abi.census.index(model), names)
    return json.loads(proof.run_checker(SELECTORS, ["bind"], [source, bodies, proof.serialized(sites)]))


def observer(opcodes):
    folder = proof.HERE / "simd_trials"
    files = [opcodes,(folder/"observer.s.in").read_bytes(),(folder/"observer.c.in").read_bytes()]
    assembly,host = proof.run_checker(SIMD,["observer"],files).split(b"\0")
    return assembly,host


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
            end = split + STATE.size*(size+1)
            check(size <= 512 and end <= len(page) and kind < len(VECTOR["kinds"]), "malformed vector trial")
            code = list(struct.unpack_from(f"<{size}I", page, body))
            yield VECTOR["kinds"][kind], code, page[split:end], None if lane == 255 else lane
            start = end
        if not after:
            break
        check(after > cursor, "vector trial cursor stalled")
        cursor = after


@dataclass(frozen=True)
class VectorComparison:
    selectors: list
    payloads: dict
    targets: dict
    coverage: dict


def compare_host(selection,raw):
    check(proof.digest(raw)==VECTOR["data"],"unexpected hardware result")
    forms = proof.serialized(selection.forms)
    rows = vector_reader("classify",selection.rows,proof.serialized([selection.forms,selection.rejected]))
    seeds = proof.run_checker(SIMD,["seeds"],[])
    predicted = proof.run_checker(SIMD,["answers"],[forms])
    data = proof.run_checker("reconciliation/vector_extra",[],[rows,seeds,raw,predicted])
    meta,traps = vector_reader("prepare",rows,data).split(b"\n",1)
    selectors,valid,ranges = json.loads(meta)
    coverage_inputs = [proof.serialized(selection.bindings),proof.serialized(valid)]
    targets,coverage = json.loads(proof.run_checker(SELECTORS,["coverage"],coverage_inputs,
                                                    trailing=[str(len(selection.tags))]))
    payloads = {i:data[start:end] for i,(start,end) in enumerate(ranges)}
    payloads.update(forms=forms,traps=traps)
    return VectorComparison(selectors,payloads,targets,coverage)


def vector_records(stream,binaries,scheduler,*,lanes=False):
    def verify(job):
        name,code,data,lane = job
        raw = words(code)
        for binary in binaries:
            observed = invoke(binary,raw)
            try:
                compare(data,observed,code)
            except ValueError as error:
                if not lanes:
                    raise
                raise ValueError(f"{name} lane={lane} word={code[-1]:08x} {error}") from error
            data = observed
        prefix = [VECTOR["kinds"].index(name)]
        if lanes:
            prefix.append(255 if lane is None else lane)
        return bytes(prefix)+proof.digest(data).encode("ascii")+raw

    records = bytearray()
    count = 0
    while batch:=list(itertools.islice(stream,64)):
        for row in scheduler(verify,batch):
            records.extend(row)
            count += 1
        if count%1024==0:
            print("Vector programs",count,flush=True)
    return records


def collect_vectors(paths,binaries=(),scheduler=map):
    stream = itertools.chain.from_iterable(
        packets(mode,paths.payloads[key],*options) for mode,key,*options in VECTOR["schedule"])
    records = vector_records(stream,binaries,scheduler)
    parents = dict(combined=build.REPORT,policy=policy.REPORT,formals=abi.REPORT,observer=REPORT,
                   objects=[build.OBJECT,policy.OBJECT],links=LINKS,coverage=paths.coverage)
    meta,inputs = vector_reader("receipt",records,proof.serialized([parents,recorded_oracles()])).split(b"\n",1)
    report,index = json.loads(meta)
    return report,index,inputs


def observe(folder, source_c, assembly, inputs):
    (folder / "native.c").write_bytes(source_c)
    (folder / "cases.s").write_bytes(assembly)
    subprocess.run(["/usr/bin/clang", "-O0", "-Wl,-reproducible", "native.c", "cases.s", "-o", "native"],
                   check=True, cwd=folder)
    exe = folder.resolve() / "native"
    run = subprocess.run([exe], cwd=folder, input=inputs, capture_output=True, timeout=120)
    check(not run.returncode and not run.stderr, f"hardware comparison {run.returncode} {run.stderr[:200]!r}")
    return run.stdout, proof.digest(exe.read_bytes())


ELEMENT_CHECKS = "reconciliation/vector_elements"


def proof_plan(mode):
    return json.loads(proof.run_checker(ELEMENT_CHECKS, ["plan", mode], []))


def vector_proof(a, model, lib, changed, selection):
    # The Makoto plan owns all pins, source names, templates and controls.
    # Reuse the authenticated packet readers and the independent Lean replay.
    plan = proof_plan("decoders" if a.bits else "elements")
    bindings = selection.bindings
    metadata = dict(bindings=bindings, tags=selection.tags,
                    forms=selection.forms, rejected=selection.rejected,
                    policy=proof.digest(changed),
                    files={name:(proof.HERE/(name+".lean")).read_text() for name in plan["modules"]})
    for name, pin in plan["parents"].items():
        _, files = proof.pinned(getattr(a, name), pin)
        metadata[name] = {key:files[key].decode() for key in plan["read"][name]}
    if plan["loops"]:
        metadata["roles"] = vector_bind(a.packet, model, bindings)
        metadata["policy_roles"] = vector_bind(a.packet, changed, bindings)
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


def vector_receipt(a,temp,model,selection,source,binaries,scheduler):
    roles = vector_bind(a.packet,model,selection.bindings)
    asm,c = observer(selection.opcodes)
    if a.archive:
        raw = read(a.archive/"hardware.bin",2<<20,VECTOR["data"])
    else:
        folder = temp/"host"
        folder.mkdir()
        raw,pin = observe(folder,c,asm,proof.run_checker(SIMD,["seeds"],[]))
        check(pin==VECTOR["host"],"wrong hardware observer")
    paths = compare_host(selection,raw)
    print("Coverage",paths.coverage,flush=True)
    report,index,inputs = collect_vectors(paths,binaries,scheduler)
    print("Totals per build",report["total"],flush=True)
    tables = dict(targets=paths.targets,bindings=selection.bindings,selectors=paths.selectors,
                  arithmetic=roles,forms=selection.forms,traces=index)
    blobs = {"hardware.bin":raw,"hardware.c":c,"cases.s":asm,"driver.c":source,"programs.bin":inputs}
    module = VECTOR["module"]
    files = {module:(proof.HERE/(module+".lean")).read_text()}
    proof.seal(a,VECTOR["report"],files,tables,report,VECTOR["imports"],VECTOR["negative"],blobs)


FIXED_PLAN = Path(__file__).with_name("fixed_closure").joinpath("profile.json").read_bytes()
FIXED = json.loads(FIXED_PLAN)


def fixed_reader(mode,*inputs):
    return proof.run_checker("reconciliation/fixed_closure",[mode],[FIXED_PLAN,*inputs])


def fixed_pins():
    return {"vector":VECTOR["report"],"vector-bits":proof_plan("elements")["pin"],
            "vector-decode":proof_plan("decoders")["pin"]}


def fixed_references(concrete,model,spans,files):
    parents = {}
    for group,pin in fixed_pins().items():
        _,contents = proof.pinned(concrete/group,pin)
        parents[group] = {key:contents[key].decode() for key in FIXED["parents"][group]}
    doc = proof.serialized([parents,files])
    names = json.loads(fixed_reader("names",doc))
    return json.loads(fixed_reader("bind",doc,definitions(model,spans,names)))


def fixed_bindings(packet,model,spans,changed,alternate,runtime):
    checker = "reconciliation/vector_fixed"
    root = packet/"inputs/new/arm-v9.4-a"
    pins = dict(abi.source.pin.arm(root,"new")[0]["inputs"])
    names = json.loads(proof.run_checker(checker,["functions"],[]))
    inputs = [definitions(code,table,names) for code,table in ((model,spans),(changed,alternate))]
    inputs.append(runtime)
    for name in FIXED["source"]:
        path = "src/"+name+".sail"
        inputs.append(read(root/path,24<<20,pins[path]))
    return json.loads(proof.run_checker(checker,["bind"],inputs))


def collect_fixed(forms,binaries=(),scheduler=map):
    data = proof.serialized(forms)
    stream = itertools.chain.from_iterable(packets(mode,data) for mode in FIXED["schedule"])
    records = vector_records(stream,binaries,scheduler,lanes=True)
    meta,inputs = fixed_reader("traces",records,data).split(b"\n",1)
    counts,index,totals = json.loads(meta)
    return counts,index,inputs,totals


def fixed_receipt(a,model,changed,lib,source,binaries,scheduler):
    files = {k:(proof.HERE/(k+".lean")).read_text() for k in FIXED["modules"]}
    spans = abi.census.index(model)
    alternate = abi.census.index(changed)
    forms,sites = fixed_references(a.concrete,model,spans,files)
    bindings = fixed_bindings(a.packet,model,spans,changed,alternate,lib["sail.c"])
    check([forms,sites]==fixed_references(a.concrete,changed,alternate,files),"policy changed caller")
    counts,traces,raw,totals = collect_fixed(forms,binaries,scheduler)
    print("FPToFixed",len(sites),"sites",len(forms),"forms per build",totals,flush=True)
    report = dict(models=[build.REPORT,policy.REPORT],links=LINKS,parents=[*fixed_pins().values(),REPORT],
                  totals=totals,counts=counts,sites=len(sites),legal=len(forms),mutations=len(bindings["controls"]),
                  oracle=recorded_oracles()["closure_vector_trials"])
    tables = dict(primitives=bindings,sites=sites,traces=traces)
    blobs = {"programs.bin":raw,"driver.c":source}
    proof.seal(a,FIXED["report"],files,tables,report,FIXED["imports"],FIXED["negative"],blobs)


def main(vectors=False,fixed=False,decoder=False):
    p = argparse.ArgumentParser(description=__doc__)
    keys = ("effects",) if decoder else ("build","policy-build")
    for name in ("packet","arm",*keys,"gmp","lean-bin"):
        p.add_argument("--"+name,type=Path,required=name in ("packet","arm","effects"))
    if fixed:
        p.add_argument("--concrete",type=Path,required=True)
    if vectors:
        p.add_argument("--vector",type=Path,help="check the packed-register proof against this packet")
        p.add_argument("--bits",type=Path,help="use this packed-register packet to check the decoder proof")
    group = p.add_mutually_exclusive_group(required=True)
    group.add_argument("--out",type=Path)
    group.add_argument("--archive",type=Path)
    a = p.parse_args()
    if decoder:
        return decoder_receipt(a)
    if vectors and a.bits and not a.vector:
        p.error("--bits requires --vector")
    if vectors and a.vector and (a.build or a.policy_build or a.gmp):
        p.error("--vector uses the existing model inputs")
    check(bool(a.lean_bin)==bool(a.out),"use --lean-bin with --out")
    check((vectors and a.vector is not None) or all(bool(v)==bool(a.out) for v in (a.build,a.policy_build,a.lean_bin,a.gmp)),
          "use --build --policy-build --lean-bin --gmp with --out")
    model,lib,_ = build.inputs(a.packet,a.arm)
    sites,_ = policy.source(a.packet)
    changed,_ = policy.apply(model,policy.select(sites))
    check(proof.digest(changed)==policy.MODEL,"different constrained selection")
    if vectors:
        selection = vector_selection(a.packet,a.arm,model)
        if a.vector:
            return vector_proof(a,model,lib,changed,selection)
    code = driver(model)
    check(code==driver(changed),"different observer ABI")
    with TemporaryDirectory() as tmp:
        temp = Path(tmp).resolve()
        binaries = paired_links(a,temp,model,lib,changed,code)
        with ThreadPoolExecutor(max_workers=3) as pool:
            schedule = pool.map if binaries else map
            if fixed:
                return fixed_receipt(a,model,changed,lib,code,binaries,schedule)
            if vectors:
                return vector_receipt(a,temp,model,selection,code,binaries,schedule)
            table = forms(a.packet,a.arm)
            receipt(a,code,table,collect(table,binaries,schedule))


if __name__=="__main__":
    if sys.argv[1:2]==["--run-decoder"]:
        del sys.argv[1]
        main(decoder=True)
    elif sys.argv[1:2]==["--run-vectors"]:
        del sys.argv[1]
        main(vectors=True)
    elif sys.argv[1:2]==["--run-fixed"]:
        del sys.argv[1]
        main(fixed=True)
    else:
        main()
