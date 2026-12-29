#!/usr/bin/env python3
"""SVE pattern-count execution effects in the fixed Armv9.4-A model."""
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import inner_effects_helpers as helpers
import terminal_boot as native
import operand_proofs as proof
import execution_dimensions as dims
from execution_dimensions import abi, parent as base, check, read

REPORT = "aaba82cc16b3eefad52627e430de2e46fc23633be065301e479d002f2064aa2e"
digest = proof.digest
VL,WIDTHS = list(helpers.LENGTHS),list(helpers.WIDTHS)


TRIALS = proof.HERE/"count_trials"
ABI,PRE,POST,TRAPS = ((TRIALS/(k+".c.in")).read_text() for k in ("ABI","PRE","POST","TRAPS"))


def harness(model,rows,calls):
    return proof.run_checker("reconciliation/count_trials",["harness"],
        [proof.serialized([rows,calls]),model,native.reset.abi(model).encode(),
         ABI.encode(),PRE.encode(),POST.encode(),TRAPS.encode()])


def cases(rows,banks):
    raw = proof.run_checker("reconciliation/count_trials",["cases"],[proof.serialized([rows,banks])])
    header,body = raw.split(b"\n",1)
    split,counts = json.loads(header)
    check(0<split<len(body) and sum(counts)==89600,"trial domain")
    groups = Counter()
    for row,n in zip(rows,counts,strict=True):
        groups[row["source"]] += n
    return body[:split],body[split:],groups


def checked_traps(data):
    check(proof.run_checker("reconciliation/count_trials",["traps"],[data])==b"65\n",
          "unexpected trap count")


def layout(mode):
    if mode=="count":
        return "d esize imm pat".split()
    if mode=="pred":
        return "VL d esize pat setflags".split()
    if mode in ("qadd","qsub"):
        return "dn esize imm pat ssize is_unsigned".split()
    return "VL dn esize imm pat".split()+(["is_unsigned"] if "q" in mode else [])


def source_effect(text):
    return proof.run_checker("reconciliation/vector_reader",["count-s"],[text.encode()]).decode()


def generated_effect(key,text,parameters):
    typ,args,ins = proof.helper_c(key,text)
    data = proof.serialized([parameters,typ,args,ins])
    return tuple(json.loads(proof.run_checker("reconciliation/vector_reader",["count-c"],[data])))


def target(k,decl,c,sig):
    s = decl.body
    op = source_effect(s)
    kind,n,visits = generated_effect(k,c,sig["parameters"])
    xs = layout(op)
    check(kind==op and xs==[x[0] for x in sig["parameters"]] and
          decl.pattern=="("+", ".join(xs)+")","incompatible body or parameters")
    finite = sig["finite"]
    es = finite["esize"]
    width, = finite.get("ssize",[64])
    check((es==WIDTHS if op=="pred" else
           len(es)==1 and es[0] in WIDTHS[int(op.startswith("z")):]) and
          width in (32,64),"wrong lane or scalar width")
    vals = dict(VL=VL,esize=es,ssize=[width],imm=list(range(1,17)),dn=list(range(32)),
                d=list(range(16 if op=="pred" else 32)))
    check(finite == {x:vals[x] for x in xs if x in vals},"incorrect domain")
    return dict(target=k,source=op,emitted=kind,parameters=sig["parameters"],sizes=es,
                width=width,statements=n,visits=visits,sailBody=digest(s.encode()),
                cBody=digest(c.encode()))


def bindings(rows,parent,info,sites_data):
    result = []
    names = {r["target"]:r for r in rows}
    pos = json.loads(parent["positions.json"])
    labels,table = [json.loads(sites_data[x+".json"]) for x in ("labels","sites")]
    check(len(labels)==11235 and all(parent[k]==sites_data[k]
          for k in ("ExecutionRows.lean","ExecutionOperands.lean")),"wrong operands")
    for ordinal,((decoder,i,t),(gated,program)) in enumerate(zip(labels,table,strict=True)):
        if t not in names:
            continue
        r = names[t]
        op = r["source"]
        idx = pos["calls"][decoder][i]
        actual = pos["rows"][idx]
        check(not gated and t==info[decoder]["target"] and pos["complete"][idx] and
              len(actual)==len(r["parameters"]),"different site")
        fields = dict(zip(layout(op),actual,strict=True))
        vl = fields.get("VL",["",0])[1]
        size = 0 if op=="pred" else fields["esize"][1]
        control = fields.get("is_unsigned",fields.get("setflags",["","false"]))[1]
        check((size in r["sizes"] or op=="pred") and control in ("true","false") and
              ("VL" not in fields or vl==VL[i]) and
              ("ssize" not in fields or fields["ssize"]==["local_literal",r["width"]]),
              "wrong call specialization")
        result.append([ordinal,decoder,i,t,program,idx,op,r["emitted"],vl,size,r["width"],control])
    expected = {(k,i,v["target"]) for k,v in info.items() if v["target"] in names
                for i in range(len(v["calls"]))}
    check({tuple(x[1:4]) for x in result} == expected and
          len(result)==len(expected)==176 and {x[3] for x in result}==names.keys() and
          len({x[1] for x in result})==64 and len({x[4] for x in result})==80 and
          len({x[5] for x in result})==80,"incomplete call domain")
    return result


def load(a):
    _,parent = dims.pinned(a.root/"execution-operands",base.REPORT)
    report,sites_data = dims.pinned(a.operands/"sites",proof.SITE_REPORT)
    _,doc = dims.pinned(a.arm/"compiler/execution-formals",abi.REPORT)
    sigs = json.loads(doc["signatures.json"])
    check(report["signatures"] == abi.REPORT and
          report["model"] == abi.dec.MODEL == native.MODEL,"different model")
    tree = a.packet/"inputs/new/arm-v9.4-a"
    pins = abi.source.pin.arm(tree,"new")[0]["inputs"]
    files = {k:read(tree/k,12<<20,p).decode() for k,p in pins}
    decls,_ = abi.source_syntax(files)
    model = read(a.arm/"compiler/fixed/arm-v9.4-a/c/armv9.c",512<<20,abi.dec.MODEL)
    spans = abi.census.index(model)
    selected = sorted(k for k in sigs if "DecodePredCount(" in decls[k].body)
    other = sorted(k for k in sigs if b"zDecodePredCount(" in model[spans[k]])
    check(selected==other and len(selected)==64 and len(sigs)==2573,"different target set")
    rows,examples = [],[]
    for k in selected:
        c = model[spans[k]].decode()
        rows.append(target(k,decls[k],c,sigs[k]))
        examples.append((decls[k].body,c))
    bodies = helpers.sources("\n".join(files.values()),model,spans)
    calls = bindings(rows,parent,json.loads(doc["sites.json"]),sites_data)
    return parent,rows,calls,bodies,examples,harness(model,rows,calls)


def table(calls,banks):
    return proof.count_table("effects",[proof.serialized(calls),proof.serialized(banks)],
                             "InnerRows.lean.in")


def controls(rows,examples,bodies):
    names = Counter()

    def reject(label,f,*args):
        try:
            f(*args)
        except ValueError:
            names[label] += 1
        else:
            raise ValueError("accepted "+label)

    def edit(text,x,y):
        check(x in text and y!=x,"empty control "+x)
        return text.replace(x,y,1)

    for r,(s,c) in zip(rows,examples,strict=True):
        mode = r["source"]
        reject("source argument order",source_effect,
               edit(s,"DecodePredCount(pat, esize)","DecodePredCount(esize, pat)"))

        def agree(text):
            op,*_ = generated_effect(r["target"],text,r["parameters"])
            check(op==mode,"wrong operation")

        reject("exception gate",agree,edit(c,"if (have_exception)","if (true)"))
        if mode=="pred":
            reject("flags",agree,edit(c,"zPSTATE.zC","zPSTATE.zV"))
            reject("predicate sense",agree,edit(c," = lt("," = gt("))
        else:
            reject("scale",agree,edit(c,"mult_int(","add_int("))
            if "q" in mode:
                reject("signedness",agree,edit(c,", zis_unsigned);",", true);"))
            elif mode!="count":
                old,new = ("add","sub") if mode.endswith("add") else ("sub","add")
                reject("wrapping direction",agree,edit(c,old+"_bits_int(",new+"_bits_int("))
        if mode=="pred" or mode.startswith("z"):
            reject("iteration bound",agree,edit(c,"(ze > ","(ze < "))

    sail,c = bodies
    for k,x,y,verify in [
        ("DecodePredCount","0b00001","0b00000",helpers.counts),
        ("SignedSatQ","gt(zi,","lt(zi,",helpers.saturation),
        ("UnsignedSatQ","gt(zi,","lt(zi,",helpers.saturation),
        ("asl_Int","sail_signed(","sail_unsigned(",helpers.saturation),
        ("Extend","sign_extend(","zero_extend(",helpers.saturation),
        ("Elem_set","mult_int(&zghz3276","add_int(&zghz3276",helpers.lanes),
        ("X_set","zneq_int(","eq_int(",lambda s,c: helpers.moves(c)),
        ("Z_set","&z_Z, z_Z,","&z_P, z_P,",lambda s,c: helpers.moves(c)),
        ("P_set","&z_P, z_P,","&z_Z, z_Z,",lambda s,c: helpers.moves(c)),
    ]:
        change = dict(c)
        change[k] = edit(c[k],x,y)
        reject(k,verify,*helpers.make(sail,change))
    return names


def main():
    p = proof.parser(__doc__)
    p.add_argument("--operands",type=Path,required=True)
    p.add_argument("--object",type=Path)
    p.add_argument("--gmp",type=Path)
    p.add_argument("--clang",type=Path,default=Path("/usr/bin/clang"))
    a = p.parse_args()
    if a.out and not (a.object and a.gmp and a.lean_bin):
        p.error("fresh replay requires --object, --gmp and --lean-bin")
    parent,rows,calls,bodies,examples,driver = load(a)
    banks,stats = helpers.check_all(*bodies)
    edits = controls(rows,examples,bodies)
    check(sum(edits.values())==281 and stats["lanes"]==1860 and stats["flags"]==214,
          "different controls or helper coverage")
    inputs,expected,groups = cases(rows,banks)
    runtime = base.values.runtime(a.packet)
    files = {k:parent[k+".lean"].decode() for k in ("ExecutionOperands","ExecutionRows")}
    for k in ("InnerEffects","InnerArguments"):
        files[k] = (proof.HERE/(k+".lean")).read_text()
    files["InnerRows"] = table(calls,banks)
    if a.archive:
        previous = json.loads(read(a.archive/"report.json",1<<20,REPORT))
        program,logs = previous["executable"],previous["logs"]
        trapped = read(a.archive/"traps.bin",1<<20)
        raw = read(a.archive/"observed.bin",16<<20)
    else:
        data,program = native.run(a.packet,a.object,a.gmp.resolve(),
                                         a.clang.resolve(),driver,inputs)
        split = 65*(10+32)*8
        trapped,raw = data[:split],data[split:]
        with TemporaryDirectory() as tmp:
            logs = base.dispatch_audit.replay(files,Path(tmp)/"proof",a.lean_bin.resolve(),1)
    checked_traps(trapped)
    check(raw == expected and len(raw)==8110080,"different native observations")
    audited = proof.validate(files,logs)
    check(audited==129,"different number of dependencies")
    data = {k+".lean":v.encode() for k,v in files.items()}
    data.update({"targets.json":proof.serialized([r["target"] for r in rows]),
                 "rows.json":proof.serialized(rows),"calls.json":proof.serialized(calls),
                 "counts.json":proof.serialized(banks),"observed.bin":raw,
                 "traps.bin":trapped,"effects.c":driver})
    report = dict(model=abi.dec.MODEL,object=native.OBJECT,signatures=abi.REPORT,
                  operands=base.REPORT,sites=proof.SITE_REPORT,runtime=digest(proof.serialized(runtime)),
                  targets=len(rows),calls=len(calls),programs=len({c[4] for c in calls}),
                  modes=Counter(r["source"] for r in rows),native=groups,inputs=digest(inputs),
                  disabled=64,syndrome="0x66000000",
                  executable=program,controls=edits,helper_stats=stats,
                  bodies=[{k:digest(v.encode()) for k,v in pair.items()} for pair in bodies],
                  audited=audited,logs=logs,files={k:digest(v) for k,v in data.items()})
    data["report.json"] = abi.serialize(report,pretty=True)
    sha = digest(data["report.json"])
    check(sha==REPORT,"different effects report "+sha)
    if a.archive:
        check({f.name for f in a.archive.iterdir()} == data.keys(),"different effects inventory")
        for k,v in data.items():
            check(read(a.archive/k,16<<20)==v,"changed "+k)
    else:
        a.out.mkdir(parents=True,exist_ok=False)
        for k,v in data.items():
            (a.out/k).write_bytes(v)
    print("Checked 64 SVE count targets at 176 sites, 89600 native results,"
          " 64 disabled comparisons, 281 controls and 129 proof dependencies.",sha)


if __name__=="__main__":
    main()
