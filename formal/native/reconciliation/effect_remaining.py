#!/usr/bin/env python3
"""Remaining single-loop vector transfers and whole-object observations."""
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import effect_remaining_reader as reader
import effect_remaining_ranges as ranges
import effect_predicate as predicate
import effect_vector as vector
import execution_sites
from open_operands import abi,base,check,dims,read
import operand_proofs as proof

REPORT = "099042cbc3b78a677f3ed79422b169b4f84f7710bad1bb80dc396bdab36009e4"
FALSE = ["valid [.number 128,.number 0,.number 8,.number 0,.number 0,.number 16] .extend",
         "valid [.number 128,.number 0,.number 8,.number 0,.number (-1)] .rotate",
         "divide false 8 (-9) 2 = 251", "divide true 8 15 0 = 255",
         "rotate 8 1 1 = 2", "estimate false 0 = 0",
         "insert 2 (fun _ => 1) (fun _ => 0) 3 5 = 1",
         "insert 2 (fun _ => 1) (fun _ => 0) 3 4 = 0"]
IMPORTS = """import RemainingBound
open NiuePay.RemainingEffect
local instance (a : Args) (m : Mode) : Decidable (valid a m) := by
  cases m <;> unfold valid <;> simp only <;> infer_instance"""


def inventory(a):
    _,doc = dims.pinned(a.arm/"compiler/execution-formals",abi.REPORT)
    _,site = dims.pinned(a.operands/"sites",execution_sites.REPORT)
    _,closure = dims.pinned(a.operands/"closure",execution_sites.PARENTS["closure"])
    _,plain = dims.pinned(a.root/"execution-operands",base.REPORT)
    _,parent = dims.pinned(a.vector,vector.REPORT)
    for k,text in vector.modules(a.inner).items():
        check(parent[k+".lean"]==text.encode(),"changed dependency "+k)
    check(all(parent[k]==b for k,b in site.items() if k.endswith(".lean")),"operand inventory")
    files = {k[:-5]:b.decode() for k,b in parent.items() if k.endswith(".lean")}
    old = set(json.loads(parent["targets.json"]))
    sigs = json.loads(doc["signatures.json"])
    root = a.packet/"inputs/new/arm-v9.4-a"
    tree = {k:read(root/k,12<<20,p).decode() for k,p in abi.source.pin.arm(root,"new")[0]["inputs"]}
    decls,_ = abi.source_syntax(tree)
    model = read(a.arm/"compiler/fixed/arm-v9.4-a/c/armv9.c",512<<20,abi.dec.MODEL)
    ix = abi.census.index(model)
    selected = sorted("zexecute_"+k for k in vector.OUTSIDE)
    check(len(selected)==21 and old.isdisjoint(selected),"changed deferred family")
    rows,examples = [],[]
    for k in selected:
        s,c = decls[k],model[ix[k]].decode()
        params = sigs[k]["parameters"]
        a0 = reader.source(s.pattern,s.body)
        a1,(count,branches) = reader.generated(k,c,sigs[k])
        check(a0==a1,"different predicate transfer "+k)
        rows.append(dict(target=k,source=a0,emitted=a1,parameters=params,
                         domain=sigs[k]["finite"],cost=[count,branches],
                         sailBody=proof.digest(s.body.encode()),cBody=proof.digest(c.encode())))
        examples.append((k,s,c,sigs[k],a0))
    positions = json.loads(plain["positions.json"])
    labels = json.loads(site["labels.json"])
    table = json.loads(site["sites.json"])
    programs = json.loads(closure["programs.json"])
    calls = []
    for n,((k,i,t),(gate,p)) in enumerate(zip(labels,table,strict=True)):
        if t not in selected:
            continue
        j = positions["calls"][k][i]
        fields = positions["rows"][j]
        check(not gate and fields[0][0]=="integer_literal"
              and fields[0][1] in (128,256,512,1024,2048)
              and len(fields)==len(sigs[t]["parameters"])==len(programs[p][1]),"site mismatch")
        if t=="zexecute_PMOV_Z_PI_B":
            check(fields[3]==["local_literal",0],"eliminated zero test")
        calls.append([n,k,i,t,p,j,len(fields),positions["complete"][j]])
    check(len(calls)==120 and len({r[1] for r in calls})==21 and sum(r[6] for r in calls)==665
          and {r[3] for r in calls}==set(selected),"incomplete specialised binding")
    files["RemainingEffect"] = (proof.HERE/"RemainingEffect.lean").read_text()
    files["RemainingEffectRows"] = predicate.render(rows,calls,programs).replace(
        "PredicateEffect","RemainingEffect")
    files["RemainingEffectCompletion"] = (proof.HERE/"RemainingEffectCompletion.lean").read_text()
    files["RemainingRangeRows"] = ranges.render(rows,calls,programs)
    for name in ("RemainingRanges","RemainingBound","RemainingSelectors"):
        files[name] = (proof.HERE/(name+".lean")).read_text()
    check(sum(r[7] for r in calls)==95,"changed ordinary sites")
    for r in rows:
        k = r["target"]
        if r["source"]=="extend":
            width, = r["domain"]["s_esize"]
            guard = ("(match size { [bitzero, _] => true, _ => false }) : bool"
                     if width==16 else "size != 0b11")
            body = " ".join(tree["src/instrs64_sve.sail"].split("function decode_"+k[9:]+" ",1)[1]
                            .split("match VL",1)[0].split())
            check("if "+guard+" then { throw(Error_Undefined()) }; let 'esize = (8 << UInt(size)); "
                  "let 's_esize = "+str(width)+";" in body,"extension size check")
        if r["source"] in ("duplicateQ","rotate"):
            for call in calls:
                if call[3]!=k:
                    continue
                history,fields = programs[call[4]]
                check((history==[] and fields[2:4]==["w7","w8"]) if r["source"]=="duplicateQ"
                      else (history==["p1"] and fields[4]=="s21"),"unexpected selector")
    return files,rows,calls,examples,model


def controls(examples):
    edits = Counter()
    for k,s,c,sig,mode in examples:
        def emit(raw):
            return reader.generated(k,raw,sig)[0]
        def sail(raw):
            return reader.source(s.pattern,raw)
        def reject(label,read,old,new):
            check(old!=new,"empty mutation")
            try:
                res = read(new)
            except (ValueError,KeyError,reader.base.Need):
                res = None
            check(res!=mode,"unnoticed "+label)
            edits[label] += 1
        reject("Sail destination",sail,s.body,s.body.replace("Z_set(","X_set("))
        reject("Sail increment",sail,s.body,s.body.replace("by 1 in inc","by 2 in inc"))
        reject("C trap",emit,c,c.replace("if (have_exception)","if (true)",1))
        reject("C upper bound",emit,c,c.replace(" > "," < ",1))
        if "sail_assert" in c:
            reject("C assertion",emit,c,c.replace("sail_assert(","wire_assert("))
        if "div_real" in c:
            reject("C quotient",emit,c,c.replace("div_real(","mult_int("))
        if "update_lbits" in c:
            reject("C bit write",emit,c,c.replace("update_lbits(","update_sbits("))
        if "zSP_read" in c:
            reject("C stack selector",emit,c,c.replace(" == INT64_C(31)"," == INT64_C(30)"))
    return edits


def verify(labels,expected,observed,denied):
    n = len({r[0] for r in labels})
    width = 42*8
    check(len(denied)==(n+1)*width and denied==denied[:width]*(n+1),"disabled vector")
    check(int.from_bytes(denied[:8],"little")==1 and
          int.from_bytes(denied[8:16],"little")==0x66000000,"vector exception")
    check(len(observed)==256*len(labels) and observed==expected,"destination")


def prepare(a):
    import effect_remaining_trials as trials
    files,rows,calls,examples,model = inventory(a)
    edits = controls(examples)
    driver = trials.harness(model,rows)
    inputs,expected,labels = trials.records(rows)
    check(len(labels)==4800,"incomplete full-object sample")
    runtime = base.values.runtime(a.packet)
    if a.archive:
        report = json.loads(read(a.archive/"report.json",1<<20,REPORT))
        observed = read(a.archive/"observed.bin",2<<20)
        denied = read(a.archive/"denied.bin",1<<20)
        binary = report["executable"]
    else:
        check(a.object and a.gmp,"supply --object and --gmp")
        raw,binary = trials.setup.native.run(a.packet,a.object,a.gmp.resolve(),
                                             a.clang.resolve(),driver,inputs)
        end = (len(rows)+1)*42*8
        denied,observed = raw[:end],raw[end:]
    verify(labels,expected,observed,denied)
    for index,label in ((0,"low byte"),(255,"high byte"),(-1+len(observed),"last byte")):
        changed = observed[:index]+bytes([observed[index]^1])+observed[index+1:]
        try:
            verify(labels,expected,changed,denied)
        except ValueError:
            edits[label] += 1
            continue
        raise ValueError("accepted "+label)
    data = {"driver.c":driver,"observed.bin":observed,"denied.bin":denied,
            "rows.json":proof.serialized(rows),"calls.json":proof.serialized(calls),
            "targets.json":proof.serialized([r["target"] for r in rows])}
    info = dict(vector=vector.REPORT,model=abi.dec.MODEL,signatures=abi.REPORT,
                targets=len(rows),decoders=len({r[1] for r in calls}),calls=len(calls),
                positions=sum(r[6] for r in calls),complete=sum(r[7] for r in calls),programs=len({r[4] for r in calls}),
                modes=Counter(r["source"] for r in rows),controls=edits,
                operations=sum(r["cost"][0] for r in rows),paths=sum(r["cost"][1] for r in rows),
                object=trials.setup.native.OBJECT,runtime=runtime,executable=binary,
                native=len(labels),inputs=proof.digest(inputs),disabled=len(rows))
    return files,data,info


def finish(a,files,data,info,logs):
    data.update({k+".lean":src.encode() for k,src in files.items()})
    info.update(audited=proof.validate(files,logs),logs=logs,negative=FALSE,
                files={k:proof.digest(b) for k,b in data.items()})
    data["report.json"] = proof.serialized(info)
    pin = proof.digest(data["report.json"])
    print("Remaining vector effects",pin,len(files),"modules",info["audited"],"declarations",
          info["targets"],"targets",info["calls"],"sites",info["native"],"native trials")
    check(pin==REPORT,"remaining pin")
    if a.archive:
        check({p.name for p in a.archive.iterdir()}==data.keys(),"remaining inventory")
        for k,b in data.items():
            check(read(a.archive/k,16<<20)==b,"changed "+k)
    else:
        a.out.mkdir(parents=True,exist_ok=False)
        for k,b in data.items():
            (a.out/k).write_bytes(b)


def main():
    p = vector.options(__doc__)
    p.add_argument("--vector",type=Path,required=True)
    p.add_argument("--object",type=Path)
    p.add_argument("--gmp",type=Path)
    p.add_argument("--clang",type=Path,default=Path("/usr/bin/clang"))
    p.add_argument("--jobs",type=int,choices=range(1,5),default=2)
    a = p.parse_args()
    check(bool(a.lean_bin)==bool(a.out),"use --lean-bin with --out")
    files,data,info = prepare(a)
    if a.archive:
        logs = json.loads(read(a.archive/"report.json",1<<20,REPORT))["logs"]
    else:
        with TemporaryDirectory() as tmp:
            work = Path(tmp)/"proof"
            logs = base.dispatch_audit.replay(files,work,a.lean_bin.resolve(),a.jobs)
            proof.reject(work,a.lean_bin.resolve(),IMPORTS,FALSE)
    finish(a,files,data,info,logs)


if __name__=="__main__":
    main()
