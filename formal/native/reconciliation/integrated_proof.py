"""Qualify the joint ASR and MOPS semantic projections for the two integrated profiles."""
from collections import Counter
import json
import re

import effect_a32 as a32
import effect_a32_runtime as shift
import effect_graph as graph
import effect_mops as mops
import effect_values as values
import integrated_build as build
import integrated_memory_binding as binding
import integrated_memory_extract as setup
import integrated_memory_resume as gate
import integrated_policy as policy
import integrated_proof_bank as bank
import integrated_proof_rows as loops
import operand_proofs as proof
from open_operands import abi, check, dims, read
from operand_proofs import digest, serialized

REPORT = "81f363d28cc9f2cfd7f16814d0529f034e890d30ae630998b564e2d72523cddc"
FILES = """
EffectA32Words IntegratedShift IntegratedShiftCall IntegratedWires
EffectMopsChoice IntegratedMemory IntegratedMemorySetup IntegratedMemoryResume
IntegratedCursor IntegratedStage IntegratedStart IntegratedStream IntegratedStore
IntegratedAddresses IntegratedFootprint IntegratedOutcome IntegratedRegisters
IntegratedRun IntegratedFinal IntegratedProtocol IntegratedOverlap IntegratedSilent
""".split()
IMPORTS = """import IntegratedSilent
import IntegratedOverlap
import IntegratedBank
open NiuePay.IntegratedMemory NiuePay.IntegratedShift NiuePay.IntegratedShiftCall
open NiuePay.IntegratedCursor NiuePay.IntegratedStage NiuePay.IntegratedStart
open NiuePay.IntegratedRows NiuePay.IntegratedWires NiuePay.IntegratedOverlap"""
FALSE = [
    "shifted 32 2147483648 33 = 0",
    "shifted 8 127 7 = 255",
    "shifted 8 128 1 = 64",
    "mask 8 = 256",
    "wrapper 0x80000000 0 1 = (2147483648,0)",
    "wrapper 0x80000000 255 0 = (4294967295,0)",
    "expected 31 32 = 33",
    "rounds ⟨.setg,true,32,42,48⟩ = 48",
    "live ⟨.set,.signedForward⟩ 0 = true",
    "safe ⟨.setg,.unsignedForward⟩ ⟨1,0,16,16⟩ 16 = true",
    "selected ⟨.cpy,.signedReverse⟩ = 0",
    "(arm1 ⟨false,0,0⟩ ⟨100,1000,4,3⟩).next.total = 5",
    "(arm2 ⟨false,0,0⟩ ⟨100,1000,4,3⟩).next.dst = 99",
    "(arm3 ⟨false,0,0⟩ ⟨100,1000,4,3⟩).next.src = 1001",
    "(arm7 ⟨true,255,0⟩ ⟨100,0,4,3⟩).events.length = 3",
    "(arm9 ⟨false,0,0⟩ ⟨64,0,16,16⟩).events.length = 3",
    "addressTag 0x0f00000000000000 = 0",
    "period ⟨.cpyf,.unsignedForward⟩ ⟨17,16,0⟩ = 2",
    "period ⟨.cpy,.signedReverse⟩ ⟨16,19,0⟩ = 2",
    "offset ⟨.cpy,.signedReverse⟩ 8 1 = 1",
    "offset ⟨.cpyf,.signedForward⟩ 8 1 = 6",
    "(arm0 ⟨false,0,0⟩ ⟨100,1000,-4,-4⟩).events.head? = some (.load 1000)",
    "(arm1 ⟨false,0,0⟩ ⟨100,1000,4,4⟩).events.head? = some (.load 1004)",
    "(arm8 ⟨true,31,0⟩ ⟨128,0,-32,-32⟩).events[1]? = some (.tag 128 0)"]


def sequence(body,terms):
    for term in terms:
        check(term in body,"missing "+term)
        body = body.split(term,1)[1]


def arithmetic(runtime,model,spans):
    check(runtime.count(shift.NEW+b"\n}")==1 and b"mpz_get_ui(op2)" in shift.NEW,
          "different repaired helper")
    text = runtime.decode()
    sequence(text,[
        "void CREATE(lbits)(lbits *rop)",
        "rop->bits = (mpz_t *)sail_malloc(sizeof(mpz_t));",
        "mpz_init(*rop->bits);","void RECREATE(lbits)(lbits *rop)",
        "mpz_set_ui(*rop->bits, 0);","void CONVERT_OF(lbits, sbits)(",
        "mpz_set_ui(*rop->bits, op.bits & safe_rshift(UINT64_MAX, 64 - op.len));",
        "sbits CONVERT_OF(sbits, lbits)(","rop.bits = mpz_get_ui(*op.bits);",
        "fbits safe_rshift(","if (n >= 64) {","return 0ul;","return x >> n;"])
    calls = {}
    for name,s in spans.items():
        body = model[s]
        if b"arith_shiftr(" not in body:
            continue
        dst,src,amt = re.findall(r"arith_shiftr\(&(\w+), (\w+), (\w+)\);",body.decode())[0]
        check(len({src,dst,amt})==3 and body.count(b"arith_shiftr(")==1,"shift operands")
        steps = []
        if name=="zASR_C":
            check(src=="zx" and amt=="zshift","ASR_C operands")
        else:
            steps += ["RECREATE(lbits)(&"+src+");","CONVERT_OF(lbits, sbits)(&"+src+","]
        steps += ["RECREATE(lbits)(&"+dst+");",f"arith_shiftr(&{dst}, {src}, {amt});",
                  ("COPY(lbits)(&((&zgsz355)->ztup0), "+dst+");" if name=="zASR_C" else
                   "CONVERT_OF(sbits, lbits)("+dst+", true);")]
        sequence(body.decode(),steps)
        calls[name] = dict(dst=dst,src=src,amount=amt,body=digest(body))
    check(len(calls)==model.count(b"arith_shiftr(")==8,"ASR coverage")
    # Source and destination must occupy distinct initialized allocations.
    # Static sites identify the scratch slots. Non-aliasing is still a
    # storage/ABI hypothesis, including for the formal parameter of ASR_C.
    slots = [r[k] for r in calls.values() for k in ("dst","src") if r[k]!="zx"]
    check(len(set(slots))==len(slots)==15,"scratch identifiers")
    ids = rb"(" + b"|".join(k.encode() for k in slots) + rb")"
    for regex in (rb"^lbits "+ids+rb";$",rb"^  CREATE\(lbits\)\(&"+ids+rb"\);$",
                  rb"^  KILL\(lbits\)\(&"+ids+rb"\);$"):
        found = re.findall(rb"\n"+regex[1:],model,re.M)
        check(sorted(found)==sorted(k.encode() for k in slots),"lbits lifecycle")
    # Every static use is accounted for by the three lifecycle lines and
    # the three operations checked above (recreate, conversion or copy, shift).
    uses = Counter(re.findall(ids+rb"\b",model))
    check(uses=={k.encode():6 for k in slots},"extra shift scratch reference")
    return calls


def stubs(files,model,spans):
    for k,temp,arg,dst in zip(mops.CHOICES,["zghz329000","zghz329011"],
                             ["CONVERT_OF(sail_int, mach_int)(&zghz329000, INT64_C(1));",
                              "COPY(sail_int)(&zghz329011, zAlignSizze);"],
                             ["zcbz35786","zcbz35824"],strict=True):
        sequence(model[spans[k]].decode(),["RECREATE(sail_int)(&"+temp+");",arg,
                 "COPY(sail_int)((*(&"+dst+")), "+temp+");"])
    check(("function AArch64_AllocationTagFromAddress tagged_address = {\n"
           "    return(tagged_address[59 .. 56])\n}") in files["src/v8_base.sail"] and
          b"safe_rshift(UINT64_MAX, 64 - 4) & (ztagged_address >> INT64_C(56))"
          in model[spans["zAArch64_AllocationTagFromAddress"]],"tag bits")
    for name in ("CPYSizeChoice","SETSizeChoice"):
        check("return(__UNKNOWN_integer())" in binding.function(files["src/stubs.sail"],"z"+name),
              "source choice")
    return mops.alignment(model,spans)


def projections(a,model,spans,files):
    _,signatures = dims.pinned(a.arm/"compiler/execution-formals",abi.REPORT)
    _,graphdata = dims.pinned(a.effects/"graph",graph.REPORT)
    _,parent = dims.pinned(a.effects/"values",values.REPORT)
    sigs = json.loads(signatures["signatures.json"])
    names = {q for q in json.loads(graphdata["keys.json"]) if not q.startswith("store ")}
    writes = set(json.loads(graphdata["writes.json"]))
    check((len(names),len(writes))==(460,48),"event dictionary")
    decls,_ = abi.source_syntax(files)
    original = json.loads(parent["targets.json"])
    programs,rows,pins = {},[],{}
    for i,key in enumerate(mops.TARGETS):
        sig = sigs[key]
        src = decls[key].body
        dst = model[spans[key]].decode()
        pins[key] = dict(sail=digest(src.encode()),c=digest(dst.encode()))
        for c,reader,text in [(False,values.data.Sail,src),(True,values.data.C,dst)]:
            machine = reader(sig,names,writes)
            machine.block(graph.syntax.body(text,c))
            terms = values.data.normalize(machine.out)
            values.Scope(len(sig["parameters"])).block(terms)
            program = json.loads(serialized(terms))
            check(program==original[key],"different terms in "+key)
            projected = loops.rows(program,i)
            if c:
                check(program==programs[key] and projected==rows[-len(projected):],
                      "different loop transition")
            else:
                programs[key] = program
                rows.extend(projected)
    return programs,rows,pins


def candidates(a):
    model,lib,patches = build.inputs(a.packet,a.arm)
    spans = abi.census.index(model)
    _,data = dims.pinned(a.effects/"mops",mops.REPORT)
    am,prior = dims.pinned(a.effects/"a32",a32.REPORT)
    check(data["choices.patch"]==patches["choices.patch"] and
          prior["arith-shiftr.patch"]==patches["arith-shiftr.patch"] and
          am["model"]==abi.dec.MODEL,"wrong repairs")
    src = a.packet/"inputs/new/arm-v9.4-a"
    files = {k:read(src/k,12<<20,pin).decode() for k,pin in abi.source.pin.arm(src,"new")[0]["inputs"]}
    calls = arithmetic(lib["sail.c"],model,spans)
    chain = stubs(files,model,spans)
    sail,helpers = a32.helpers.sources(files,model,spans)
    wires = a32.helpers.shifts(sail,helpers)
    check(serialized(wires)==prior["wires.json"],"different shift selectors")
    _,setup_tables = binding.checked(a,model)
    programs,arms,pins = projections(a,model,spans,files)
    controls = loops.changes(programs)
    revised,_ = policy.apply(model,policy.select(policy.source(a.packet)[0]))
    check(digest(revised)==policy.MODEL,"different constraint profile")
    changed = abi.census.index(revised)[policy.CALL]
    before = spans[policy.CALL]
    check(model[:before.start]==revised[:changed.start] and
          model[before.stop:]==revised[changed.stop:],"unrelated policy change")
    generated = dict(IntegratedMemoryExtracted=setup.lean(setup_tables["effects"]),
                     IntegratedMemoryGate=gate.lean(setup_tables["resume"]),
                     IntegratedRows=loops.generate(arms),
                     IntegratedBank=bank.generate(wires,prior["EffectA32Rows.lean"].decode()))
    tables = dict(targets=programs,steps=arms,controls=controls,shifts=calls,pins=pins,
                  alignment=chain,setup=setup_tables["effects"],resume=setup_tables["resume"])
    info = dict(build=build.REPORT,model=build.MODEL,object=build.OBJECT,runtime=shift.FIXED,
                policy=policy.REPORT,policyModel=policy.MODEL,policyObject=policy.OBJECT,
                a32=a32.REPORT,graph=graph.REPORT,values=values.REPORT,mops=mops.REPORT,
                signatures=abi.REPORT,targets=len(programs),loops=8,tagLoops=2,arms=len(arms),
                asrSites=len(calls),asrAmounts=len(wires[0][2]),selectors=33*len(wires[0][2]),
                mutations=len(controls))
    return generated,tables,info


def main():
    a = values.iv.options(__doc__,["packet","arm","effects"])
    generated,tables,info = candidates(a)
    files = {k:(proof.HERE/(k+".lean")).read_text() for k in FILES}
    check(not files.keys() & generated.keys(),"duplicate module")
    print("Models",info["targets"],"arms",info["arms"],"negative edits",info["mutations"],
          flush=True)
    proof.seal(a,REPORT,files|generated,tables,info,IMPORTS,FALSE)


if __name__=="__main__":
    main()
