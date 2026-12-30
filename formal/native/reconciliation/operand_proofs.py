"""Replay the new operand proofs and authenticate their exact inputs."""
import argparse
from collections import Counter,defaultdict,namedtuple
from functools import lru_cache
from hashlib import sha256
from itertools import islice
import json
import os
from pathlib import Path
import re
import sys
import subprocess
from tempfile import TemporaryDirectory

import dispatch_audit
from dispatch_audit import ExecutionSignatures as abi, check

read = abi.source.pin.read

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from core_binding import run_checker
sys.path.pop(0)


def parser(doc):
    p = argparse.ArgumentParser(description=doc)
    for name in ("packet","arm","root"):
        p.add_argument("--"+name,type=Path,required=True)
    dest = p.add_mutually_exclusive_group(required=True)
    dest.add_argument("--archive",type=Path)
    dest.add_argument("--out",type=Path)
    p.add_argument("--lean-bin",type=Path)
    return p


def serialized(value):
    return (json.dumps(value,sort_keys=True,separators=(",",":"))+"\n").encode()


def digest(data):
    return sha256(data).hexdigest()


def native(mode, first, second):
    return run_checker("reconciliation/operand_audit", [mode], [first.encode(),second.encode()])


def write_checker(mode,rows):
    return run_checker("reconciliation/write_traces",[mode],[serialized(rows)])


def freeze(value):
    return tuple(map(freeze,value)) if isinstance(value,list) else value


class OperandPacket:
    """Packet transport and the lexical data interface shared by the proof stages."""

    dispatch_audit = dispatch_audit
    release = abi.census
    C_HASH = "d5770a018f6fe7b4dae2eea68c1bbd807b1f3176009d91df33adc9f442bacb52"
    REPORT = "a68626925467f17a6690cfd30ba433fe432025e59661072c5578b3cc329638e4"
    REPLAY = "reconciliation/operand_replay"
    ATOMS = "reconciliation/operand_atoms"
    SOURCES = "reconciliation/operand_sources"

    @staticmethod
    def source(mode, rows):
        raw = json.dumps(rows, separators=(",", ":")).encode()
        result = json.loads(run_checker(base.SOURCES, [mode], [raw]))
        check(len(result) == len(rows), "missing operand observations")
        return result

    @staticmethod
    def classify(mode, rows):
        return json.loads(run_checker(base.ATOMS, [mode], [serialized(rows)]))

    @staticmethod
    def replay(mode, *inputs):
        return json.loads(run_checker(base.REPLAY, [mode], [serialized(value) for value in inputs]))

    class Sail:
        def __init__(self, text, *, predicate_widths=False, raw=None):
            self.text = text
            if raw is None:
                raw, = base.source("predicate" if predicate_widths else "sail", [text])
            self.raw = raw
            self.widths, self.initial, self.bindings, copies, self.first, self.calls, self.trees = raw
            self.copies = defaultdict(list, copies)

        def expression(self, name):
            tree = self.trees.get(name)
            check(tree is not None, "unresolved source operand "+name)
            return freeze(tree)

    class Target:
        Write = namedtuple("Write", "line operation operands")

        def __init__(self, text, widths, *, raw=None):
            self.text, self.widths = text, widths
            self.lines = text.splitlines()
            if raw is None:
                raw, = base.source("target", [[text,widths]])
            self.raw = raw
            writes, self.refresh, self.declared, self.calls = raw[:4]
            self.rows = {key:[self.Write(*r) for r in group] for key,group in writes.items()}

        def tree(self, name, limit):
            rows = self.rows.get(name)
            check(rows and rows[-1].line < limit, "unordered or missing writes "+name)
            tree = self.raw[4].get(name)
            check(tree is not None, self.raw[6].get(name, "unresolved operand "+name))
            return freeze(tree)

    @staticmethod
    def query(mode, sail, target, x, y, call, fields=None):
        result, = base.source("query", [[sail.raw, target.raw, fields or {}, [[mode,x,y,call]]]])
        return freeze(result[0])

    @staticmethod
    def trace(sail, target, x, y, call):
        return base.query("trace", sail, target, x, y, call)

    @staticmethod
    def named_tree(sail, target, x, y, call):
        return base.query("named", sail, target, x, y, call)

    @staticmethod
    def named_binding(sail, target, x, y, call, fields):
        return base.query("binding", sail, target, x, y, call, fields)

    @staticmethod
    def context(sail, target, fields, calls, types, enums):
        names = {t[6:].replace("zz", "z") for t in types if t.startswith("enum z")}
        table = {k:enums[k] for k in names if k in enums} if enums is not None else None
        return [sail.raw, target.raw, fields, list(calls), types, table, target.text]

    @staticmethod
    def observed(iterator):
        while batch := list(islice(iterator, 48)):
            sources = base.source("sail", [item[1] for item in batch])
            widths = [{k:w for k,(_,w) in item[3].items()} for item in batch]
            code = [[item[2], fields | s[0]] for item,fields,s in zip(batch,widths,sources,strict=True)]
            targets = base.source("target", code)
            pairs, contexts, bindings, plans = [], [], [], []
            for row, fields, s, t in zip(batch, widths, sources, targets, strict=True):
                key, body, c, locations, calls, types, enums = row
                sail = base.Sail(body, raw=s)
                target = base.Target(c, fields | sail.widths, raw=t)
                contexts.append(base.context(sail, target, locations, enumerate(calls), types, enums))
                bindings.append([s, t, fields, calls])
                plans.append([key, c, calls, types])
                pairs.append((sail, target, fields))
            values = base.classify("classify", base.source("observation", contexts))
            details = base.source("bindings", bindings)
            orders = base.replay("orders", plans)
            for row, ctx, atoms, emitted, plan in zip(batch, pairs, values, details, orders, strict=True):
                yield (*row, *ctx, atoms, emitted, plan)

    @staticmethod
    def read_arguments(iterator):
        evidence, groups, examples, samples = [], [], {}, {}
        for row in base.observed(iter(iterator)):
            key, source, c, loc, calls, types, enums, s, t, fields, rows, emitted, plan = row
            groups.append([key, [call[2] for call in calls], rows])
            for i, (xs, ys, kinds) in enumerate(calls):
                if not xs:
                    continue
                for item, typ, val in zip(emitted[i], types, rows[i], strict=True):
                    x, y, kind = item[:3]
                    samples.setdefault(val[0], (s, t, loc, i, x, y, kind, typ))
                    if kind == "anonymous":
                        examples.setdefault(item[3][0], (source, c, fields, x, y, i))
            decisions = list(base.inspect_orders(s, t, fields, calls, plan, examples))
            evidence.append([key, emitted, decisions])
        report, traces, bindings = base.replay("audit", evidence)
        report["mechanized"], positions = base.classify("inventory", groups)
        report["controls"] = base.mutations(examples, samples, enums)
        return report, dict(anonymous=traces, named=bindings, positions=positions)

    @staticmethod
    def slot_observation(sample, enums, changed=None):
        s, t, loc, i, x, y, kind, typ = sample
        if changed is not None:
            t = base.Target(changed, t.widths)
        row = base.context(s, t, loc, [(i, ([x], [y], [kind]))], [typ], enums)
        result, = base.source("observation", [row])
        return result

    @staticmethod
    def runtime(packet):
        with TemporaryDirectory() as tmp:
            lib = Path(tmp)/"lib"
            base.release.stage_library(packet/"inputs/releases/sail-0.19.tbz", lib)
            root = packet/"inputs/new/arm-v9.4-a"
            hashes = dict(abi.source.pin.arm(root, "new")[0]["inputs"])
            read = abi.source.pin.read
            source = read(lib/"sail.c", 2 << 20)
            header = read(lib/"sail.h", 2 << 20)
            prelude = read(root/"src/prelude.sail", 12 << 20, hashes["src/prelude.sail"])
        return json.loads(run_checker(base.ATOMS, ["runtime"], [source, header, prelude]))

    @staticmethod
    def inputs(packet, path):
        """Run the original signature audit, then reread both sets of bindings."""
        data = abi.documents(packet,path)
        digest = sha256(data["report.json"]).hexdigest()
        check(digest == abi.REPORT,"unqualified input signatures")
        entries = json.loads(data["sites.json"])
        signatures = json.loads(data["signatures.json"])
        enums = json.loads(data["report.json"])["enums"]
        dispatch = abi.dec.documents(packet,path)
        check(sha256(dispatch["report.json"]).hexdigest() == abi.dec.REPORT,"dispatch argument audit")
        slices = json.loads(dispatch["bindings.json"])
        root = packet/"inputs/new/arm-v9.4-a"
        hashes = dict(abi.source.pin.arm(root,"new")[0]["inputs"])
        files = {name:abi.source.pin.read(root/name,12 << 20,hashes[name]).decode()
                 for name in (*abi.source.INSTRUCTIONS,"src/prelude.sail")}
        check("function __UNKNOWN_integer() : unit -> int = undefined\n" in files["src/prelude.sail"],
              "different integer choice")
        _,bodies = abi.source_syntax(files)
        fields = abi.dec.read_source(files)
        code = abi.source.pin.read(path,512 << 20,abi.dec.MODEL)
        spans = abi.census.index(code)
        for key,row in entries.items():
            target,actuals,sail = bodies[key]
            check(target == row["target"] and actuals == [x for x,_,_ in row["calls"]]+row["pruned"],
                  "different source invocation")
            abi_types = [a[3] for a in signatures[target]["parameters"]]
            c = code[spans[key]].decode()
            params,_ = abi.head(c,key)
            shape = fields[key]
            check(abi.dec.shape(shape.args) == shape.pattern,"source entry pattern")
            check(slices[key]["slices"] == list(map(list,shape.slices)),"source slice mismatch")
            locations = {abi.encode(x):pair for x,pair in zip(shape.args,shape.slices,strict=True)}
            if locations:
                check(params == ", ".join("uint64_t "+name for name in locations),"entry widths")
            else:
                check(re.fullmatch(r"unit zgsz3\d+",params),"unit entry")
            yield key,sail,c,locations,row["calls"],abi_types,enums

    @staticmethod
    def origins(sail, target, pair, call):
        history = [[x, y, sail.bindings[x], sail.first.get(x), sail.copies[x]] for x, y in pair]
        rows = {k: [target.refresh.get(k, []), [[r.line, r.operation, r.operands] for r in writes]]
                for k, writes in target.rows.items()}
        return base.replay("origin", [target.calls[call], history, rows])

    @staticmethod
    def trace_pair(sail, target, pair, call):
        for x, y in pair:
            base.trace(sail, target, x, y, call)
        return base.origins(sail, target, pair, call)

    @staticmethod
    def rejection(fn, *args):
        try:
            fn(*args)
        except ValueError as exc:
            return str(exc)
        raise ValueError("accepted changed operand")

    @staticmethod
    def inspect_orders(sail, target, fields, calls, plan, examples):
        """Feed each re-read permutation through the independent producer reader."""
        for i, pair, variants, boundary in plan:
            reason = base.origins(sail, target, pair, i)
            failures = [base.rejection(base.trace_pair, sail, target, changed, i) for changed in variants]
            edge = None
            if boundary is not None:
                examples["LDRBT"] = (sail.text, target.text, fields, calls[i], i)
                replacement = base.Target(boundary, fields | sail.widths)
                changed, = variants
                for x, y in changed:
                    base.trace(sail, replacement, x, y, i)
                message = base.rejection(base.origins, sail, replacement, changed, i)
                edge = dict(old=dict(pair), new=dict(changed), rejection=message, same_values=True)
            yield [i, pair, reason, failures, edge]

    @staticmethod
    def mutations(examples, samples, enums):
        """Only the producer reader sees the edited Sail/C as fresh input."""
        boundary = examples["LDRBT"]
        source, code, fields, (xs, ys, _), call = boundary
        pair = [(xs[j], ys[j]) for j in (2, 6)]
        controls = dict(boundary=boundary, slots=[],
                        arithmetic=[[op, examples[op][1]] for op in ("sub", "mod", "repeat", "asl")])
        for op, sample in samples.items():
            context = base.slot_observation(sample, enums)
            path = (base.classify("path", [context])[0][0][0]
                    if op in ("signed", "unsigned", "joined_signed", "joined_unsigned") else None)
            controls["slots"].append([op, sample[1].text, context, path])
        rejected = {}
        for kind, key, name, text in base.replay("controls", controls):
            if kind == "allow":
                check(base.trace_pair(base.Sail(source), base.Target(text, fields), pair, call) == "undefined_identity",
                      "guard boundary changed")
                continue
            if kind == "slot":
                changed = base.slot_observation(samples[key], enums, text)
                value = base.rejection(base.classify, "classify", [changed])
            elif kind == "trace":
                body, _, widths, x, y, i = examples[key]
                sail = base.Sail(body)
                value = base.rejection(base.trace, sail, base.Target(text, widths | sail.widths), x, y, i)
            else:
                check(kind in ("source", "origin"), "unknown operand mutation")
                sail = base.Sail(text if kind == "source" else source)
                target = base.Target(code, fields | sail.widths) if kind == "source" else base.Target(text, fields)
                value = base.rejection(base.trace_pair, sail, target, pair, call)
            abi.insert(rejected, name, value)
        return rejected


base = OperandPacket


def helper_c(key,text):
    """Read one generated definition and resolve its local labels in Makoto."""
    data = run_checker("reconciliation/helper_syntax",[],[key.encode(),text.encode()])
    return freeze(json.loads(data))


@lru_cache(maxsize=192)
def helper_sail(key,text,mode=":helper-s"):
    """Cache only immutable trees. Every changed body gets a fresh parse."""
    raw = run_checker("reconciliation/helper_syntax",[],[mode.encode(),text.encode()])
    name,args,body = freeze(json.loads(raw))
    check(name==key,"wrong source "+key)
    return args,body


def projected(histories):
    rows = json.loads(write_checker("project",histories))
    check(len(rows)==len(histories),"missing write projection")
    return [(freeze(t),sorted(keys)) for t,keys in rows]


def contracts(expressions):
    replies = json.loads(write_checker("contracts",expressions))
    check(len(replies)==len(expressions),"missing reply inventory")
    return [sorted(names) for names in replies]


def expressions(mode,rows):
    keys,lean = write_checker(mode,rows).split(b"\n",1)
    refs = {freeze(term):f"e{i}" for i,term in enumerate(json.loads(keys))}
    return refs,lean.decode()


def validate(files,logs):
    check(logs.keys() == files.keys(),"proof module inventory")
    claims = 0
    for name,raw in files.items():
        try:
            claims += int(native("audit",raw,logs[name]))
        except ValueError as exc:
            raise ValueError("invalid proof dependencies in "+name) from exc
    return claims


def reject(root,lean,imports,controls):
    claims = list(controls)
    check(all("\n" not in s and "\r" not in s for s in claims),"multi-line control")
    header, source = native("examples",imports.strip(),"\n".join(claims)).split(b"\n",1)
    (root/"False.lean").write_bytes(source)
    r = subprocess.run([lean/"lean","-j1","False.lean"],cwd=root,text=True,
                       env=dict(os.environ,LEAN_PATH=str(root),LEAN_NUM_THREADS="1"),
                       stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    check(r.returncode == 1,"unexpected Lean exit\n"+r.stdout[:1500])
    try:
        native("diagnostics",f"{int(header)} {len(claims)}",r.stdout)
    except ValueError as exc:
        raise ValueError("unexpected negative replay\n"+r.stdout[:1500]) from exc


def seal(args,pin,files,tables,report,imports,controls,blobs=None,*,jobs=1,label=None,details=(),
         parents=None):
    check(bool(args.lean_bin) == bool(args.out),"use --lean-bin with --out")
    if args.archive:
        logs = json.loads(read(args.archive/"report.json",1<<20,pin))["logs"]
    else:
        with TemporaryDirectory() as tmp:
            root,lean = Path(tmp).resolve()/"proof",args.lean_bin.resolve()
            prior,expected = parents or ({},{})
            check(prior.keys().isdisjoint(files),"duplicate proof module")
            logs = base.dispatch_audit.replay(prior|files,root,lean,jobs)
            check({k:logs.pop(k) for k in prior}==expected,"different parent logs")
            reject(root,lean,imports,controls)
    data = {k+".json":serialized(v) for k,v in tables.items()}
    data.update({name+".lean":s.encode() for name,s in files.items()})
    if blobs:
        check(not data.keys() & blobs.keys(),"duplicate filename")
        data.update(blobs)
    report.update(logs=logs,audited=validate(files,logs),negative=controls,
                  files={k:digest(v) for k,v in data.items()})
    data["report.json"] = serialized(report)
    identity = digest(data["report.json"])
    if label:
        print(label,identity,len(files),"modules",report["audited"],"declarations",*details,flush=True)
    else:
        print("Report",identity,report["audited"],"declarations",flush=True)
    publish(args,pin,data)


def publish(args,pin,data,*,exact=True):
    check(digest(data["report.json"]) == pin,"different proof report")
    if args.archive:
        if exact:
            check(set(p.name for p in args.archive.iterdir()) == data.keys(),"archive inventory")
        for k,v in data.items():
            check(read(args.archive/k,16<<20) == v,"changed "+k)
    else:
        args.out.mkdir(parents=True,exist_ok=False)
        for k,v in data.items():
            (args.out/k).write_bytes(v)


AUDIT = HERE/"operand_audit"
STAGES = json.loads((AUDIT/"stages.json").read_bytes())


PATH_REPORT = STAGES["paths"]["report"]
WRITE_REPORT = STAGES["writes"]["report"]
REPLY_REPORT = STAGES["replies"]["report"]
LENGTH_REPORT = STAGES["lengths"]["report"]
JOIN_REPORT = STAGES["join"]["report"]
SITE_REPORT = STAGES["sites"]["report"]
SITE_PARENTS = STAGES["sites"]["parents"]
INVENTORY = HERE/"operand_inventory"
DIMENSION_REPORT = STAGES["dimensions"]["report"]


def pinned(root,report):
    data = json.loads(read(root/"report.json",1<<20,report))
    return data,{k:read(root/k,16<<20,pin) for k,pin in data["files"].items()}


def inventory(mode,*inputs):
    return run_checker("reconciliation/operand_inventory",[mode] if mode else [],inputs)


def open_positions(arm,root):
    """Return the remaining argument rows with the operand family in the last column."""
    sig,source = pinned(arm/"compiler/execution-formals",abi.REPORT)
    ops,proof = pinned(root/"execution-operands",base.REPORT)
    dim,supplement = pinned(root/"execution-dimensions",DIMENSION_REPORT)
    identities = serialized([abi.dec.MODEL,abi.REPORT,base.REPORT,sig,ops,dim])
    raw = inventory(None,identities,source["sites.json"],proof["positions.json"],
                    proof["named.json"],proof["anonymous.json"],supplement["dimensions.json"])
    return list(map(tuple,json.loads(raw)))


Dimension = namedtuple("Dimension",
    "key target fields signature site scratch line shapes indices body code")


def dimension_row(case):
    from top_reader import ControlReader, flatten
    reader = ControlReader(case.code,True)
    head = reader.c_head()
    ops = flatten(reader.block())
    calls = case.site["calls"]
    args,domains,dims = case.signature
    native = list(abi.CALL.finditer(case.code))
    raw = [[m[1],m[2],m[3].split(", ")] for m in native]
    record = [case.body,case.target,list(case.fields.items()),[[x.source,x.abi] for x in args],
              domains,dims,calls,case.key,case.site["target"],head,reader.peek()=="<end>",
              raw,case.scratch,case.line,case.shapes,case.indices,ops]
    result = json.loads(inventory(":dimension",serialized(record)))
    if result["size_slot"] is not None:
        # Independently match the original C tokens, including scratch renamings.
        for (_,ys,_),m in zip(calls,native,strict=True):
            begin = case.code.rindex("int64_t "+ys[1]+";",0,m.start())
            abi.dimension_block(case.code[begin:m.start()],ys[0],abi.encode("esize"),ys[1],case.scratch)
    return result


def dimension_controls(examples):
    computed = examples["computed"]
    original = {k:sample.code for k,sample in examples.items()}
    original["Sail"] = computed.body
    edits = inventory(":dimension-edits",serialized(original),(INVENTORY/"dimension-edits.json").read_bytes())
    results = {}
    def refuse(title,case):
        try:
            dimension_row(case)
        except ValueError as error:
            results[title] = str(error)
        else:
            raise ValueError("accepted mutation "+title)
    for name,kind,changed in json.loads(edits):
        sample = computed._replace(body=changed) if kind=="Sail" else examples[kind]._replace(code=changed)
        refuse(name,sample)
    shapes = json.loads(serialized(computed.shapes))
    shapes[0][1] = ["integer_literal",512]
    refuse("reused slot",computed._replace(shapes=shapes))
    check(len(results)==21,"incomplete dimension controls")
    return results


def dimension_inputs(a):
    sme = "src/instrs64_sme.sail"
    _,formals = pinned(a.arm/"compiler/execution-formals",abi.REPORT)
    report,values = pinned(a.operands,base.REPORT)
    check(report["signatures"]==abi.REPORT and report["model"]==abi.dec.MODEL and
          values["ExecutionOperands.lean"]==(HERE/"ExecutionOperands.lean").read_bytes(),
          "changed operand input")
    retained = json.loads(values["positions.json"])
    root = a.packet/"inputs/new/arm-v9.4-a"
    inputs = dict(abi.source.pin.arm(root,"new")[0]["inputs"])
    files = {k:read(root/k,12<<20,inputs[k]).decode() for k in abi.source.INSTRUCTIONS}
    prelude = read(root/"src/prelude.sail",2<<20,inputs["src/prelude.sail"])
    with TemporaryDirectory() as tmp:
        lib = Path(tmp)/"lib"
        base.release.stage_library(a.packet/"inputs/releases/sail-0.19.tbz",lib)
        runtime = read(lib/"sail.c",2<<20,base.C_HASH)
    selectors = abi.dec.read_source(files)
    definitions,callers = abi.source_syntax(files)
    model = read(a.arm/"compiler/fixed/arm-v9.4-a/c/armv9.c",512<<20,abi.dec.MODEL)
    spans = abi.census.index(model)
    prototypes = {m[1].decode():m.end() for m in abi.PROTOTYPE.finditer(model)}
    rows,examples = {},{}
    for key,site in json.loads(formals["sites.json"]).items():
        calls = site["calls"]
        if not any(c.startswith("dimension_") for _,_,labels in calls for c in labels):
            continue
        target,xs,body = callers[key]
        decl = definitions[target]
        check(target==site["target"] and decl.file==sme and xs==[c[0] for c in calls]
              and not site["pruned"],"different Sail calls")
        entry = selectors[key]
        check(entry.pattern==abi.dec.shape(entry.args),"Sail entry")
        fields = dict(zip(entry.args,entry.slices,strict=True))
        start = files[sme].index("function "+key[1:]+" ")
        line = files[sme].count("\n",0,start)+4
        block = model[prototypes[key]:spans[key].start].decode()
        scratch = {name:typ for typ,name in abi.SCRATCH.findall(block)}
        indices = retained["calls"][key]
        shapes = [retained["rows"][idx] for idx in indices]
        case = Dimension(key,decl.name,fields,abi.parse_sail(decl),site,scratch,line,shapes,
                         indices,body,model[spans[key]].decode())
        rows[key] = dimension_row(case)
        examples.setdefault("folded" if rows[key]["size_slot"] is None else "computed",case)
    return rows,examples,prelude,runtime


def dimension_proofs(a):
    rows,examples,prelude,runtime = dimension_inputs(a)
    controls = dimension_controls(examples)
    source = inventory(":dimension-rows",serialized(rows),(INVENTORY/"DimensionRows.lean.in").read_bytes(),
                       prelude,runtime)
    stats,table = source.split(b"\n",1)
    files = {k:(HERE/(k+".lean")).read_text() for k in ("ExecutionOperands","ExecutionDimensions")}
    files["DimensionRows"] = table.decode()
    if a.archive:
        logs = json.loads(read(a.archive/"report.json",1<<20,DIMENSION_REPORT))["logs"]
    else:
        check(a.lean_bin,"supply --lean-bin for fresh replay")
        with TemporaryDirectory() as tmp:
            logs = base.dispatch_audit.replay(files,Path(tmp)/"proof",a.lean_bin.resolve(),1)
    audited = base.dispatch_audit.verified(files,logs)
    check(audited==31,"incomplete supplement")
    report = dict(json.loads(stats),model=abi.dec.MODEL,operands=base.REPORT,signatures=abi.REPORT,
                  runtime=base.C_HASH,controls=controls,logs=logs,proof_checks=audited)
    data = {name+".lean":body.encode() for name,body in files.items()}
    data["dimensions.json"] = abi.serialize(rows,pretty=True)
    report["files"] = {k:digest(v) for k,v in data.items()}
    data["report.json"] = abi.serialize(report,pretty=True)
    publish(a,DIMENSION_REPORT,data)
    print("Checked 195 guarded SME calls, 21 edits and 31 proof dependencies.",DIMENSION_REPORT)


def site_inputs(args,parents):
    records = {}
    for key,pin in parents.items():
        report,raw = pinned(getattr(args,key),pin)
        check(report["model"] == abi.dec.MODEL,"model")
        if key == "entry":
            check(report["parents"].items() >= (SITE_PARENTS.items() - {("entry",pin)}),
                  "incompatible proof modules")
        records[key] = raw
    _,source = pinned(args.arm/"compiler/execution-formals",abi.REPORT)
    return records,source["sites.json"],abi.dec.MODEL


def site_modules(stage,plan,records):
    inherited = [(key[:-5],raw.decode()) for parent in records.values()
                 for key,raw in parent.items() if key.endswith(".lean") and
                 (stage != "closure" or key != "DimensionRows.lean")]
    local = [(key,(HERE/(key+".lean")).read_text()) for key in plan["local"]]
    return combine(stage,inherited,local)


SCALAR_TEMPLATES = HERE/"scalar_forms/guards.json"
TRIALS = HERE/"operand_trials"


def trial_driver(kind,model,abi,*extra):
    return run_checker("reconciliation/operand_trials",[kind+"-c"],[
        (TRIALS/"expected.json").read_bytes(),model,abi.encode(),
        (TRIALS/(kind+".c.in")).read_bytes(),*extra])


def scalar_driver(packet,arm,root):
    import terminal_boot as driver
    tree = packet/"inputs/new/arm-v9.4-a"
    pins = abi.source.pin.arm(tree,"new")[0]["inputs"]
    text = "\n".join(read(tree/name,12<<20,pin).decode() for name,pin in pins)
    model = read(arm/"compiler/fixed/arm-v9.4-a/c/armv9.c",512<<20,abi.dec.MODEL)
    check(abi.dec.MODEL == driver.MODEL,"object model mismatch")
    spans = abi.census.index(model)
    ids = scalar_helpers(text,model,spans)
    body = model[spans["zCurrentInstrSet"]]
    abi.census.correspond((TRIALS/"select.c.in").read_bytes(),body)
    ids["zCurrentInstrSet"] = digest(body)
    features = json.loads(read(root/"feature-bank/report.json",1<<20,driver.FEATURES))
    check(features["model"] == abi.dec.MODEL and digest(model[spans["zIsFeatureImplemented"]])
          == features["fragments"]["zIsFeatureImplemented"],"feature inputs")
    source = trial_driver("scalar",model,driver.reset.abi(model),text.encode(),
                          serialized(features["features"]))
    return source,ids


def scalar_answers():
    raw = run_checker("reconciliation/operand_trials",["answers"],
                      [(TRIALS/"ScalarTrialAnswers.lean.in").read_bytes()])
    header,payload = raw.split(b"\n",1)
    report,scans,runs = json.loads(header)
    end = 8*report["observations"]
    files = {k:(HERE/(k+".lean")).read_text() for k in STAGES["trials"]["local"]}
    files["ScalarTrialAnswers"] = payload[end:].decode()
    return payload[:end],files,report,{"scans.json":serialized(scans),"routes.json":serialized(runs)}


def scalar_compare(actual,expected):
    run_checker("reconciliation/operand_trials",["compare"],[actual,expected])


def scalar_trials(args,plan):
    import terminal_boot as driver
    source,ids = scalar_driver(args.packet,args.arm,args.root)
    expected,files,summary,data = scalar_answers()
    with TemporaryDirectory() as tmp:
        lib = Path(tmp)/"lib"
        driver.gen.stage_library(args.packet/"inputs/releases/sail-0.19.tbz",lib)
        for name,pin in driver.reset.NEW_RUNTIME.items():
            driver.reset.checked(lib/name,pin)
    if args.archive:
        archived = json.loads(read(args.archive/"report.json",1<<20,plan["report"]))
        raw = read(args.archive/"observed.bin",1<<20)
        program = archived["executable"]
    else:
        raw,program = driver.run(args.packet,args.object,args.gmp.resolve(),
                                 (args.clang or Path("/usr/bin/clang")).resolve(),source,b"")
    scalar_compare(raw,expected)
    if args.lean_bin:
        with TemporaryDirectory() as tmp:
            logs = base.dispatch_audit.replay(files,Path(tmp)/"proof",args.lean_bin.resolve(),1)
        checked = validate(files,logs)
        check(checked == 61,"proof dependencies")
        print("Lean and leanchecker verified",checked,"declarations.")
    data.update({"scalar.c":source,"observed.bin":raw})
    data.update({k+".lean":v.encode() for k,v in files.items()})
    summary.update(model=abi.dec.MODEL,object=driver.OBJECT,features=driver.FEATURES,
                   runtime=driver.reset.NEW_RUNTIME,executable=program,bodies=ids,
                   files={k:digest(v) for k,v in data.items()})
    data["report.json"] = serialized(summary)
    publish(args,plan["report"],data)
    print("Checked 112 scans, 15872 instruction and IT replies each, one MemOp choice"
          " and 21 negative controls.",plan["report"])


def scalar_scan(high):
    name = "zHighestSetBit" if high else "zLowestSetBit"
    helpers = json.loads(SCALAR_TEMPLATES.read_bytes())["helpers"]
    return next(template for key,template,*_ in helpers if key == name)


def scalar_match(expected,actual,*mutations):
    abi.census.correspond(expected.encode(),actual.encode())
    for changed in mutations:
        try:
            abi.census.correspond(expected.encode(),changed.encode())
        except ValueError:
            continue
        raise ValueError("accepted changed scalar C body")
    return digest(actual.encode())


def scalar_helpers(text,model,spans):
    templates = SCALAR_TEMPLATES.read_bytes()
    offsets = {k:(spans[k].start,spans[k].stop) for k,*_ in json.loads(templates)["helpers"]}
    pairs = run_checker("reconciliation/scalar_forms",["helpers"],
                        [text.encode(),model,serialized(offsets),templates])
    ids = {}
    for name,*streams in json.loads(pairs):
        body = scalar_match(*streams)
        if name:
            ids[name] = body
    return ids


def scalar_guard(gate,sail,code,controls=False):
    data = run_checker("reconciliation/scalar_forms",["guard"],
                       [serialized([gate,sail,code,controls]),SCALAR_TEMPLATES.read_bytes()])
    error,*streams = json.loads(data)
    return gate,error,scalar_match(*streams)


SCALAR_CONSTANTS = json.loads((HERE/"scalar_bindings/constants.json").read_bytes())


def scalar_binding(mode, rows):
    inputs = [serialized(rows)]
    if mode == "collect":
        inputs.append(serialized(SCALAR_CONSTANTS))
    return json.loads(run_checker("reconciliation/scalar_bindings", [mode], inputs))


def scalar_records(packet, arm, root, inspection=None):
    """Re-read the authenticated decoder and compare every selected producer."""
    rows = scalar_binding("select", open_positions(arm, root))
    _, calls = pinned(arm/"compiler/execution-formals", abi.REPORT)
    sites, signatures = [json.loads(calls[f+".json"]) for f in ("sites","signatures")]
    _, forms = pinned(arm/"compiler/formals", abi.dec.REPORT)
    bindings = json.loads(forms["bindings.json"])
    tree = packet/"inputs/new/arm-v9.4-a"
    files = {k:read(tree/k, 12<<20, h).decode()
             for k,h in abi.source.pin.arm(tree, "new")[0]["inputs"]}
    _, bodies = abi.source_syntax(files)
    dec = abi.dec.read_source({k:files[k] for k in abi.source.INSTRUCTIONS})
    model = read(arm/"compiler/fixed/arm-v9.4-a/c/armv9.c", 512<<20, abi.dec.MODEL)
    spans = abi.census.index(model)
    if inspection is not None:
        inspection("\n".join(files.values()), model, spans)

    keys = iter(rows)
    records, source = [], {}
    while names := list(islice(keys, 48)):
        originals = []
        for key in names:
            target, actuals, body = bodies[key]
            code = model[spans[key]].decode()
            shape = dec[key]
            params, _ = abi.head(code, key)
            source[key] = body, code
            originals.append([key, rows[key], target, actuals, sites[key], shape.args, shape.slices,
                              shape.pattern, bindings[key]["slices"], params,
                              signatures[target]["parameters"], body, code])
        sail = base.source("sail", [entry[11] for entry in originals])
        prepared = scalar_binding("prepare", [entry+[s[0]] for entry,s in zip(originals,sail,strict=True)])
        generated = base.source("scalar", [[entry[12],p[3]] for entry,p in zip(originals,prepared,strict=True)])
        requests = [[s,t,{},p[4]] for p,s,t in zip(prepared,sail,generated,strict=True)]
        checked = base.source("query", requests)
        group = []
        for p,s,t,trees in zip(prepared,sail,generated,checked,strict=True):
            extra = traced = None
            if p[6]:
                # Keep the first observation before adding the local byte.
                # The native expansion checks its C declaration separately.
                extra, = base.source("scalar", [[source[p[0]][1], p[3] | {"zimm8":8}]])
                traced, = base.source("query", [[s,extra,{},p[4]]])
            group.append([p,s,t,trees,extra,traced])
        records.extend(scalar_binding("collect", group))
    return records, source


def scalar_proofs(args,plan):
    bodies = {}
    def inspect(text,model,spans):
        bodies.update(scalar_helpers(text,model,spans))
    records, source = scalar_records(args.packet, args.arm, args.root, inspect)
    inputs = serialized([SCALAR_CONSTANTS, records])
    raw = run_checker("reconciliation/scalar_forms",["catalog"],[inputs])
    summary,lean = raw.split(b"\n",1)
    report,tables,gates = json.loads(summary)
    tables["guards"] = {k:scalar_guard(gate,*source[k],controls=True) for k,gate in gates.items()}
    report.update(bodies=bodies,mutations=2*len(gates)+len(bodies),
                  model=abi.dec.MODEL,signatures=abi.REPORT,
                  operands=base.REPORT,dimensions=DIMENSION_REPORT,runtime=base.runtime(args.packet))
    files = {k:(HERE/(k+".lean")).read_text() for k in plan["local"]}
    _,parent = pinned(args.root/"execution-operands",base.REPORT)
    check(files["ExecutionOperands"].encode() == parent["ExecutionOperands.lean"],"parent module")
    files["ScalarCorpus"] = lean.decode()
    seal(args,plan["report"],files,tables,report,plan["imports"],plan["negative"])
    print("Checked 2,666 positions, 201 typed expressions, 576 local selectors and 40 immediate tests.")


def condition_module(base,raw):
    import decode_bodies as body
    # The prior proof uses fixed local names. Verify the renamed form and
    # its 39 declaration controls before generating ConditionObserved.
    steps = body.condition_steps(raw)
    names = body.condition_spec("locals.json")
    renamed = body.condition("rename",body.canonical(steps),names,raw.encode())
    abi.census.correspond(raw.encode(),renamed)
    body.condition_declarations(renamed.decode())
    source = body.condition("sail-source",base.encode()).decode()
    return body.condition_observed(source,renamed.decode())


def condition_entry(mode,*files):
    return run_checker("reconciliation/condition_entry",[mode],files)


def condition_proofs(args,plan):
    import terminal_boot as driver
    directory = HERE/"condition_entry"
    _,bindings = pinned(args.writes,WRITE_REPORT)
    _,parents = pinned(args.root/"execution-operands",base.REPORT)
    _,formal = pinned(args.arm/"compiler/execution-formals",abi.REPORT)
    sites = json.loads(formal["sites.json"])
    tree = args.packet/"inputs/new/arm-v9.4-a"
    texts = {k:read(tree/k,12<<20,h).decode()
             for k,h in abi.source.pin.arm(tree,"new")[0]["inputs"]}
    _,bodies = abi.source_syntax(texts)
    model = read(args.arm/"compiler/fixed/arm-v9.4-a/c/armv9.c",512<<20,abi.dec.MODEL)
    spans = abi.census.index(model)
    sc = texts["src/v8_base.sail"]
    condition_entry("support",sc.encode(),texts["src/fetch.sail"].encode(),
                    model[spans["zConditionPassed"]],(directory/"PASS.c.in").read_bytes(),
                    model[spans["zAArch32_CurrentCond"]],(directory/"GET.c.in").read_bytes())
    raw = model[spans["zConditionHolds"]]
    files = {k:(HERE/(k+".lean")).read_text() for k in plan["local"]}
    files["ConditionObserved"] = condition_module(sc,raw.decode())
    check(bindings["ExecutionOperands.lean"]==parents["ExecutionOperands.lean"],"different basis")
    for k in ("ExecutionWrites","ExecutionOperands"):
        files[k] = bindings[k+".lean"].decode()
    rows = []
    for k,site in sites.items():
        target,actuals,sail = bodies[k]
        c = model[spans[k]]
        if "ConditionPassed" in sail or b"zConditionPassed" in c:
            rows.append([k,target,actuals,sail,c.decode(),site])
    gates,params,targets,calls,positions = json.loads(condition_entry(
        "domain",serialized(rows),(directory/"OUTER.c.in").read_bytes()))
    fields = [json.loads(bindings[k+".json"]) for k in ("bindings","locals","traces")]
    uses = json.loads(condition_entry("uses",serialized([gates,*fields])))
    native = condition_entry("harness",model,driver.reset.abi(model).encode(),
                             serialized(params),(directory/"NATIVE.c.in").read_bytes())
    if args.archive:
        prior = json.loads(read(args.archive/"report.json",1<<20,plan["report"]))
        response = read(args.archive/"observed.bin",1<<20)
        exe = prior["executable"]
    else:
        response,exe = driver.run(args.packet,args.object,args.gmp.resolve(),
                                  args.clang.resolve(),native,b"")
    expected = condition_entry("observations",serialized(len(gates)))
    check(response==expected,"wrong native gate reply or skip")
    info = dict(model=abi.dec.MODEL,signatures=abi.REPORT,writes=WRITE_REPORT,
                object=driver.OBJECT,executable=exe,helper=digest(raw),decoders=len(gates),
                targets=targets,calls=calls,arguments=positions,mutations=3*len(gates)+39,
                native_conditions=256,skipped=112*len(gates))
    seal(args,plan["report"],files,dict(gates=gates,uses=uses),info,plan["imports"],plan["negative"],
         {"harness.c":native,"observed.bin":response})
    print("Checked 1,022 conditional decoders, 256 NZCV/condition pairs and 114,464 native skips.")


def arithmetic_proofs(args,plan):

    report,parent = pinned(args.writes,WRITE_REPORT)
    meta,extended = pinned(args.replies,REPLY_REPORT)
    operands,_ = pinned(args.root/"execution-operands",base.REPORT)
    runtime = base.runtime(args.packet)
    check(meta["writes"] == WRITE_REPORT and report["model"] == meta["model"] == abi.dec.MODEL
          and runtime == operands["runtime"],"wrong arithmetic parents")
    traces = json.loads(parent["traces.json"])
    elisions = sorted(freeze(x) for x,_ in report["elisions"])
    keys,table = write_checker("writes",[traces,elisions]).split(b"\n",1)
    check(table == parent["ExecutionWritesRows.lean"] == extended["ExecutionWritesRows.lean"],
          "wrong expression identifiers")
    inputs = [traces,json.loads(parent["bindings.json"]),json.loads(keys)]
    summary,source = write_checker("ranges",inputs).split(b"\n",1)
    stats,products,shifts = json.loads(summary)
    model = read(args.arm/"compiler/fixed/arm-v9.4-a/c/armv9.c",512<<20,abi.dec.MODEL)
    spans = abi.census.index(model)
    gmp = []
    ordered = sorted(shifts)
    prepared = syntax("prepare",[model[spans[key]].decode() for key,_ in ordered])
    for (key,index),code in zip(ordered,prepared,strict=True):
        gmp.append([key,index,code.splitlines()[index]])
    write_checker("range-source",[runtime["functions"]["shl_int"],[r[2] for r in gmp]])
    stats.update(model=abi.dec.MODEL,writes=WRITE_REPORT,replies=REPLY_REPORT,
                 operands=base.REPORT,gmp=gmp,controls=plan["controls"])
    files = {k[:-5]:v.decode() for k,v in extended.items() if k.endswith(".lean")}
    files.update({k:(HERE/(k+".lean")).read_text() for k in plan["local"]})
    files["ExecutionWriteArithmeticRows"] = source.decode()
    operand_delivery(args,plan["report"],stats,products,files,
                     "Checked 4,840 integer writes and all 26 guarded arithmetic terms.")


def closure_proofs(args,plan):
    records = {}
    paths = [("parent",args.root/"execution-operands",base.REPORT),
             ("dimensions",args.root/"execution-dimensions",DIMENSION_REPORT)]
    paths.extend((key,getattr(args,key),pin) for key,pin in plan["parents"].items())
    for key,path,pin in paths:
        report,records[key] = pinned(path,pin)
        check(report["model"]==abi.dec.MODEL and report["signatures"]==abi.REPORT,"wrong compiler model")
    files = site_modules("closure",plan,records)
    _,formals = pinned(args.arm/"compiler/execution-formals",abi.REPORT)
    parent = json.loads(records["parent"]["positions.json"])
    scalar,writes,helpers = (records[k] for k in ("scalar","writes","helpers"))
    def array(*items):
        return b"["+b",".join(items)+b"]"
    selectors = array(scalar["instances.json"],scalar["forms.json"],scalar["locals.json"],
                      writes["prefixes.json"],writes["locals.json"])
    rules = array(serialized(open_positions(args.arm,args.root)),
                  scalar["positions.json"],writes["positions.json"],helpers["positions.json"],
                  helpers["choices.json"],helpers["deterministic.json"],helpers["rules.json"],
                  writes["bindings.json"],selectors)
    inputs = array(rules,serialized(parent["rows"]),json.dumps(parent["calls"]).encode(),
                   records["dimensions"]["dimensions.json"],formals["sites.json"])
    raw = run_checker("reconciliation/operand_catalog",["complete"],[
        inputs,files["ExecutionRows"].encode(),(HERE/"operand_catalog/OperandCorpus.lean.in").read_bytes()])
    header,source = raw.split(b"\n",1)
    tables,report = json.loads(header)
    files["OperandCorpus"] = source.decode()
    report.update(model=abi.dec.MODEL,operands=base.REPORT,signatures=abi.REPORT,
                  dimensions=DIMENSION_REPORT,parents=plan["parents"])
    print("Composed",report["programs"],"ordered programs for",report["calls"],"calls",flush=True)
    seal(args,plan["report"],files,tables,report,plan["imports"],plan["negative"])
    print("Checked",report["positions"],"positions across",report["targets"],"targets.")


def entry_proofs(args,plan):
    records,sites,model = site_inputs(args,plan["parents"])
    files = site_modules("entry",plan,records)
    closure,condition = records["closure"],records["condition"]
    raw = run_checker("reconciliation/ordered_sites",["--entry"],[
        closure["calls.json"],closure["programs.json"],condition["gates.json"],
        records["scalar"]["forms.json"],sites,condition["uses.json"],
        records["writes"]["bindings.json"],records["writes"]["locals.json"],
        records["carry"]["positions.json"],records["replies"]["positions.json"]])
    uses,coverage = json.loads(raw)
    report = dict(model=model,parents=plan["parents"],coverage=coverage,
                  positions=len(uses),modules=len(files))
    seal(args,plan["report"],files,{"uses":uses},report,plan["imports"],plan["negative"])
    print("Checked",len(files),"modules, 584 write arguments, 5 vector reads and 1,078 conditional calls.")


def ordered_sites(args):
    records,source,model = site_inputs(args,SITE_PARENTS)
    closure = records["closure"]
    data = run_checker("reconciliation/ordered_sites",[],[
        closure["calls.json"],closure["programs.json"],closure["locations.json"],
        records["writes"]["traces.json"],records["condition"]["gates.json"],
        records["scalar"]["forms.json"],source,
        (HERE/"ordered_sites/OrderedSites.lean.in").read_bytes()])
    header,lean = data.split(b"\n",1)
    labels,sites,states = json.loads(header)
    files = {k[:-5]:v.decode() for k,v in records["entry"].items() if k.endswith(".lean")}
    files["OperandSites"] = (HERE/"OperandSites.lean").read_text()
    files["OrderedSites"] = lean.decode()
    info = dict(parents=SITE_PARENTS,model=model,signatures=abi.REPORT,
                conditions=dict(write=404,outer_only=674),programs=4821,calls=len(sites),it=len(states))
    return files,dict(labels=labels,sites=sites,it=states),info


def selector(mode,rows):
    return json.loads(run_checker("reconciliation/length_selectors",[mode],[serialized(rows)]))


def syntax(mode,rows):
    # Each decoder has its own line numbers and its own branch stack.
    for i in range(0,len(rows),128):
        batch = rows[i:i+128]
        data = run_checker("reconciliation/decoder_syntax",[mode],[b"".join(map(serialized,batch))])
        values = data.splitlines()
        check(len(values)==len(batch),"decoder syntax batch length")
        yield from map(json.loads,values)


def lexical(sources,targets):
    sources = syntax("sail",sources)
    targets = syntax("c",targets)
    for (_,paths),pair in zip(sources,targets,strict=True):
        yield paths,pair


def target_flow(pair,widths):
    code,guards = pair
    q = base.Target(code,widths)
    q.paths = guards
    return q


def decoder_bindings(body,fields,scans,*,predicates=False):
    sail = base.Sail(body,predicate_widths=predicates)
    sail.paths,pair = scans
    return sail,target_flow(pair,{k:v[1] for k,v in fields.items()}|sail.widths)


def coverage(patterns):
    return json.loads(run_checker("reconciliation/predicate_terms",["coverage"],[serialized(patterns)]))


# A decoder keeps both original texts for the independent exit and
# location checks. Only lexical path reconstruction uses the adapted pair.
Decoder = namedtuple("Decoder","body code fields source target observed generated")


def event_rows(mode,rows):
    rules = HERE/"inner_events/events.json"
    return json.loads(run_checker("reconciliation/inner_events",[mode],
                                  [serialized(rows),rules.read_bytes()]))


def observations(texts):
    marked = event_rows("mark",[s.splitlines() for s in syntax("normal",texts)])
    calls = [paths.get("#calls",[]) for _,paths in syntax("sail",marked)]
    tagged = event_rows("source",[[what for _,_,what in row] for row in calls])
    return [[((kind,value),freeze(row[i][0]),row[i][1]) for i,kind,value in group]
            for row,group in zip(calls,tagged,strict=True)]


def observed_c(flow,rows=None):
    if rows is None:
        rows, = event_rows("generated",[flow.lines])
    return [((kind,value),flow.paths[i],i) for i,kind,value in rows]


def erased_arms(decoders):
    data = serialized([[k,d.observed] for k,d in decoders.items()])
    settings = (HERE/"inner_events/events.json").read_bytes()
    flags = json.loads(run_checker("reconciliation/decoder_exits",["flags"],[data,settings]))
    return dict(zip(decoders,flags,strict=True))


def aligned_events(k,decoder,flow,*,changed=False,erased=None):
    """Pair live source events with the C positions used to resolve predicates."""
    if erased is None:
        erased = erased_arms({k:decoder})[k]
    events = []
    for (event,path,n),dead in zip(decoder.observed,erased,strict=True):
        if dead:
            continue
        if k==abi.INSERT and n==decoder.observed[-1][2]:
            check([z for z,_,side in path[-2:] if not side]==[("esize","128"),("esize","256")],
                  "erased fallback cases")
            path = path[:-2]
        events.append((event,path,n))
    generated = observed_c(flow,None if changed else decoder.generated)
    return list(zip(events,generated,strict=True))


def return_observation(code, *, transfers=False):
    mode = "transfers" if transfers else "earlier"
    batch = [next(syntax("expand",[code])).splitlines()]
    row, = json.loads(run_checker("reconciliation/decoder_exits",[mode],[serialized(batch)]))
    return row


def decoder_corpus(args,*,source=True,target=True,locations=None):
    tree = args.packet/"inputs/new/arm-v9.4-a"
    files = {k:read(tree/k,12<<20,h).decode()
             for k,h in abi.source.pin.arm(tree,"new")[0]["inputs"]}
    _,bodies = abi.source_syntax(files,locations=locations)
    shapes = abi.dec.read_source({k:files[k] for k in abi.source.INSTRUCTIONS})
    info,raw = pinned(args.arm/"compiler/execution-formals",abi.REPORT)
    _,dispatch = pinned(args.arm/"compiler/formals",abi.dec.REPORT)
    _,closed = pinned(args.operands/"sites",SITE_REPORT)
    sites = json.loads(raw["sites.json"])
    bindings = json.loads(dispatch["bindings.json"])
    order = json.loads(closed["labels.json"])
    model = read(args.arm/"compiler/fixed/arm-v9.4-a/c/armv9.c",512<<20,abi.dec.MODEL)
    spans = abi.census.index(model)
    rows,originals = [],{}
    for k,r in sites.items():
        name,actuals,body = bodies[k]
        shape = shapes[k]
        fields = dict(zip(map(abi.encode,shape.args),shape.slices,strict=True))
        code = model[spans[k]].decode()
        params,_ = abi.head(code,k)
        rows.append([k,r["target"],r["calls"],r["pruned"],name,actuals,
                     abi.dec.shape(shape.args),shape.pattern,list(fields),shape.slices,
                     bindings[k]["slices"],params,abi.CALL.findall(code),body,code])
        originals[k] = body,code,fields
    adapted = event_rows("corpus",[rows,order])
    del rows
    result = {}
    # Bound the size of the temporary C statement arrays independently
    # of the number of decoders. Line indices are local to each function.
    names = list(originals)
    check(len(adapted)==len(names),"missing adapted decoder")
    for i in range(0,len(names),128):
        keys = names[i:i+128]
        inputs = adapted[i:i+128]
        targets = [originals[k][1] if c is None else c for k,(_,_,c) in zip(keys,inputs,strict=True)]
        obs = observations([text for _,text,_ in inputs]) if source else [None]*len(keys)
        gen = event_rows("generated",[s.splitlines() for s in syntax("prepare",targets)]) if target else [None]*len(keys)
        for k,(s,_,_),c,a,b in zip(keys,inputs,targets,obs,gen,strict=True):
            result[k] = Decoder(*originals[k],s,c,a,b)
    return result,info,files,model,spans


def selector_input(body,code,pruned,labels,scans):
    paths,(expanded,guards) = scans
    sources = [l.strip().removesuffix(";") for l in body.strip().splitlines()]
    calls = [p for p,_,_ in paths.get("#calls",[])]
    reads = [code.count("zCurrent"+key+"_read(UNIT);") for key in ("VL","SVL")]
    return [sources,calls,expanded.splitlines(),guards,len(pruned),labels,reads+[body.strip().splitlines()[0]]]


def write_inputs(sail,target,fields,rows):
    calls = sail.paths["#calls"]
    items = [[x,y,calls[i][1],target.calls[i],ty] for x,y,i,ty in rows]
    return [condition_flow(target),fields,sail.bindings,sail.initial,sail.paths,items]


def selector_history(body,code,fields,scans,record,alias):
    kind = record["mode"]
    if kind in ("VL","SVL"):
        return None,None
    first = record["emitted"]["at"]
    sail,target = decoder_bindings(body,fields,scans)
    key = "idxdsize" if kind=="insert" else record["source"]["key"]
    name = abi.encode(key)
    request = write_inputs(sail,target,fields,[(key,name,0,[key,name,"int","int64_t"])])
    ((entries,vals,ty),), = condition_run("writes",[request],{})
    if kind=="insert":
        _,_,guard = scalar_guard("imm5",body,code)
        (size,), = condition_run("trees",[[kind,condition_flow(target),[["zesizze",first]]]])
        return selector("history",[kind,fields["zimm4"],fields["zimm5"],guard,
                                   sail.expression("size"),sail.expression("esize"),
                                   size,vals])
    writes = [[s,c,erased] for _,s,c,_,erased in entries]
    shadow, = target.rows[alias]
    (trace,needs), = projected([(vals,ty)])
    return selector("history",[kind,key,name,alias,first,record["source"]["at"],record["gated"],
                               writes,[shadow.operation,shadow.operands,shadow.line],
                               len(sail.copies[key]),any("&"+name in l for l in target.lines),
                               trace,needs])


def selector_batch(samples):
    targets,removed = [],[]
    for _,code,_,pruned in samples:
        labels = []
        if pruned:
            lines = next(syntax("prepare",[code])).splitlines()
            code,labels = selector("reduce",[code,lines])
        targets.append(code)
        removed.append(labels)
    scans = list(lexical([s[0] for s in samples],targets))
    messages = [selector_input(body,c,pruned,labels,scan)
                for (body,_,_,pruned),c,labels,scan in zip(samples,targets,removed,scans,strict=True)]
    records = selector("records",messages)
    for sample,c,scan,item in zip(samples,targets,scans,records,strict=True):
        body,_,fields,_ = sample
        record,alias,left,right = item
        trace,record["origin"] = selector_history(body,c,fields,scan,record,alias)
        yield record,trace,left,right


def selector_helpers(text,model,spans):
    import terminal_boot
    source = text.encode()
    inventory = terminal_boot.flag("features",source)
    terminal_boot.flag("current",source,inventory)
    wrappers = json.loads(inventory)[2]
    low = next(s for s in json.loads(SCALAR_TEMPLATES.read_bytes())["sail"]
               if s.startswith("function LowestSetBit "))
    check(wrappers["HaveSME"]==233 and text.count(low)==1,"SME or scan binding")
    templates = [terminal_boot.flag("template",inventory,str(i).encode())
                 for i in (len(wrappers),list(wrappers).index("HaveSME"))]
    templates.append(scalar_scan(False).encode())
    names = ("zCurrentVL_read","zHaveSME","zLowestSetBit")
    code = {name:model[spans[name]] for name in names}
    for key,template in zip(names,templates,strict=True):
        abi.census.correspond(template,code[key])
    return {k:digest(v) for k,v in code.items()}


def selector_controls(samples):
    edits = json.loads((HERE/"length_selectors/edits.json").read_bytes())
    checks = []
    for label,mode,side,changed in selector("mutations",[samples,edits]):
        sample = list(samples[mode])
        sample[side] = changed
        try:
            next(selector_batch([sample]))
        except (ValueError,IndexError,KeyError,StopIteration):
            checks.append(label)
        else:
            raise ValueError("accepted change "+label)
    return checks


def length_projection(packet,arm,root,operands):
    parent,bound = pinned(operands/"sites",SITE_REPORT)
    check(parent["model"]==abi.dec.MODEL and parent["signatures"]==abi.REPORT,
          "wrong site parent")
    order,control = [json.loads(bound[key+".json"]) for key in ("labels","sites")]
    offsets = {k:n for n,(k,i,_) in enumerate(order) if i==0}
    check(len(order)==len(control)==11235 and len(offsets)==3909,"site count")
    _,sigs = pinned(arm/"compiler/execution-formals",abi.REPORT)
    expected = json.loads(sigs["sites.json"])
    _,forms = pinned(arm/"compiler/formals",abi.dec.REPORT)
    bindings = json.loads(forms["bindings.json"])
    _,dimension = pinned(root/"execution-dimensions",DIMENSION_REPORT)
    existing = json.loads(dimension["dimensions.json"])
    tree = packet/"inputs/new/arm-v9.4-a"
    files = {k:read(tree/k,12<<20,h).decode() for k,h in abi.source.pin.arm(tree,"new")[0]["inputs"]}
    _,bodies = abi.source_syntax(files)
    fields = abi.dec.read_source({k:files[k] for k in abi.source.INSTRUCTIONS})
    model = read(arm/"compiler/fixed/arm-v9.4-a/c/armv9.c",512<<20,abi.dec.MODEL)
    spans = abi.census.index(model)
    helpers = selector_helpers("\n".join(files.values()),model,spans)
    records,samples = {},{}
    keys = [k for k in sorted(expected) if len(expected[k]["calls"])>1]
    inventory = []
    for start in range(0,len(keys),128):
        group = keys[start:start+128]
        batch = []
        for k in group:
            shape = fields[k]
            ranges = bindings[k]["slices"]
            field_map = dict(zip(map(abi.encode,shape.args),ranges,strict=True))
            batch.append((bodies[k][2],model[spans[k]].decode(),field_map,expected[k]["pruned"]))
        expanded = syntax("prepare",[s[1] for s in batch])
        for k,sample,result,prepared in zip(group,batch,selector_batch(batch),expanded,strict=True):
            body,code,field_map,pruned = sample
            record,trace,left,right = result
            target,actuals,_ = bodies[k]
            site,shape = expected[k],fields[k]
            params,_ = abi.head(code,k)
            source = [[i,s.strip().removesuffix(";")] for i,s in enumerate(body.strip().splitlines())
                      if "assert(" in s]
            emitted = [[i,"sail_assert(false," in s] for i,s in enumerate(prepared.splitlines())
                       if "sail_assert(" in s]
            inventory.append([k,site["target"],site["calls"],pruned,target,actuals,
                              abi.dec.shape(shape.args),shape.pattern,list(field_map),shape.slices,
                              bindings[k]["slices"],params,abi.CALL.findall(code),offsets[k],record,
                              source,emitted,left,right,trace])
            records[k] = record
            samples.setdefault(record["mode"],sample)
            if record["gated"]:
                samples.setdefault("gated",sample)
    sites,tagged,positions,arms,assertions,unreachable = selector("inventory",[order,control,inventory])
    check(len(records)==1769 and len(positions)==9095 and set(existing)<=records.keys() and
          sum(len(v["calls"]) for v in expected.values() if len(v["calls"])==1)==2140,
          "multiple call inventory")
    check(len(assertions)==75 and len(unreachable)==58,"selector assertions")
    checks = selector_controls(samples)
    ids,source = write_checker("selectors",tagged).split(b"\n",1)
    for i,(k,(offset,target,n),idx) in enumerate(zip(keys,sites,json.loads(ids),strict=True)):
        records[k].update(offset=offset,target=target,count=n,program=idx,inventory_index=i)
    lean = {k:bound[k+".lean"].decode() for k in STAGES["lengths"]["parents"]}
    lean["InnerLengths"] = (HERE/"InnerLengths.lean").read_text()
    lean["InnerLengthRows"] = source.decode()
    stats = dict(model=abi.dec.MODEL,signatures=abi.REPORT,formals=abi.dec.REPORT,
                 dimensions=DIMENSION_REPORT,sites=SITE_REPORT,decoders=len(records),
                 calls=len(positions),sizes=Counter(len(r["c_calls"]) for r in records.values()),
                 modes=Counter(r["mode"] for r in records.values()),helpers=helpers,controls=checks,
                 fallback=Counter(ty for r in records.values() for k,i,ty,*_ in r["fallbacks"]),
                 programs=len({r["program"] for r in records.values()}),prior_dimensions=len(existing))
    for key in ("source_assertions","transfers","skipped","source_calls","c_calls"):
        stats[key] = sum(len(r[key]) for r in records.values())
    return stats,dict(paths=records,positions=positions,arms=arms,assertions=assertions,
                      unreachable=unreachable),lean


def operand_bundle(stats,products,files,logs):
    import dispatch_audit
    data = {k+".json":serialized(body) for k,body in products.items()}
    data.update({k+".lean":v.encode() for k,v in files.items()})
    stats.update(logs=logs,audited=dispatch_audit.verified(files,logs),
                 files={k:digest(v) for k,v in data.items()})
    data["report.json"] = abi.serialize(stats,pretty=True)
    return data


def operand_delivery(args,pin,stats,products,files,label):
    import dispatch_audit
    if args.archive:
        logs = json.loads(read(args.archive/"report.json",1<<20,pin))["logs"]
    else:
        check(args.lean_bin,"supply --lean-bin for fresh proof replay")
        with TemporaryDirectory() as stage:
            logs = dispatch_audit.replay(files,Path(stage)/"proof",args.lean_bin.resolve(),1)
    publish(args,pin,operand_bundle(stats,products,files,logs))
    print(label,pin)


def length_proofs(args):
    stats,products,files = length_projection(args.packet,args.arm,args.root,args.operands)
    operand_delivery(args,LENGTH_REPORT,stats,products,files,
                     "Verified selectors for 9,095 static calls in 1,769 decoders.")


def decoder_join(packet,arm,root,operands,lengths):
    """Rebuild both input projections and require identical qualified payloads."""
    from collections import Counter
    from types import SimpleNamespace
    s,sd = pinned(operands/"sites",SITE_REPORT)
    l,ld = pinned(lengths,LENGTH_REPORT)
    check(s["model"]==l["model"]==abi.dec.MODEL and l["sites"]==SITE_REPORT and
          s["signatures"]==l["signatures"]==abi.REPORT,"incompatible parents")
    _,sig = pinned(arm/"compiler/execution-formals",abi.REPORT)
    raw = abi.documents(packet,arm/"compiler/fixed/arm-v9.4-a/c/armv9.c")
    check(raw.pop("report.json")==abi.source.pin.read(arm/"compiler/execution-formals/report.json",
                                                    1<<20,abi.REPORT) and raw==sig,"site projection")
    expected = json.loads(raw["sites.json"])
    sources = SimpleNamespace(arm=arm,**{k:operands/k for k in SITE_PARENTS})
    parent,products,_ = ordered_sites(sources)
    check({k+".lean":body.encode() for k,body in parent.items()} |
          {k+".json":serialized(v) for k,v in products.items()} == sd,"operand projection")
    stats,extra,files = length_projection(packet,arm,root,operands)
    recomputed = operand_bundle(stats,extra,files,l["logs"])
    check(recomputed.pop("report.json")==abi.source.pin.read(lengths/"report.json",1<<20,LENGTH_REPORT)
          and recomputed==ld,"length projection")
    check(all(files[k]==parent[k] for k in files.keys()&parent.keys()),"unequal imported proofs")
    shapes = expected,products["labels"],products["sites"],extra["paths"],extra["arms"],extra["positions"]
    payload = run_checker("reconciliation/decoder_join",[],[
        serialized(shapes),(HERE/"decoder_join/InnerJoinRows.lean.in").read_bytes()])
    header,lean = payload.split(b"\n",1)
    headers,controls,gated_decoders,gated_calls,source,emitted = json.loads(header)
    files.update(parent)
    files["InnerJoin"] = (HERE/"InnerJoin.lean").read_text()
    files["InnerJoinIndex"] = (HERE/"InnerJoinIndex.lean").read_text()
    files["InnerJoinRows"] = lean.decode()
    info = dict(model=abi.dec.MODEL,parents=dict(sites=SITE_REPORT,lengths=LENGTH_REPORT),
                signatures=abi.REPORT,controls=controls,calls=len(products["labels"]),
                decoders=len(headers),sites_by_size=Counter(h[3] for h in headers),
                gated_decoders=gated_decoders,gated_calls=gated_calls,
                source_slots=source,c_slots=emitted)
    return files,dict(headers=headers,labels=products["labels"],sites=products["sites"]),info


def lookup_source(headers, targets):
    def token(value):
        check(isinstance(value,str) and value and not any(c.isspace() for c in value),"target name")
        return value
    names = "".join(token(name)+"\n" for name in targets)
    rows = "".join(f"{token(name)} {calls}\n" for _,name,_,calls,_,_ in headers)
    return run_checker("reconciliation/operand_audit", ["lookup"],
                       [names.encode(),rows.encode(),(AUDIT/"EffectLookupRows.lean.in").read_bytes()]).decode()


def combine(stage, inherited, local):
    def manifest(entries):
        for name,source in entries:
            check(name and not any(c.isspace() for c in name),"invalid module name")
            yield name+" "+digest(source.encode())+"\n"
    request = "".join(manifest(inherited))+"\n"+"".join(manifest(local))
    selected = native("combine",stage,request)
    return {name:source for (name,source),keep in zip(inherited+local,selected,strict=True)
            if keep == ord("1")}


def return_rows(graph,steps):
    template = (HERE/"decoder_exits/ReturnRows.lean.in").read_bytes()
    data = run_checker("reconciliation/decoder_exits",["render"],[serialized([graph,steps]),template])
    count,source = data.split(b"\n",1)
    return source.decode(),int(count)


def decoder_returns(args,plan):
    locations = {}
    rs,_,_,model,spans = decoder_corpus(args,target=False,locations=locations)
    expanded = syntax("expand",[d.code for d in rs.values()])
    inputs = [[k,*locations[k],d.body.splitlines(),d.observed,d.code,code.splitlines()]
              for (k,d),code in zip(rs.items(),expanded,strict=True)]
    functions = [[name,s.start,s.stop] for name,s in spans.items()]
    settings = (HERE/"inner_events/events.json").read_bytes()
    output = run_checker("reconciliation/decoder_exits",["audit"],
                         [serialized([inputs,functions]),settings,model])
    throws,steps,graph,report = json.loads(output)
    tables = dict(throws=dict(zip(rs,throws,strict=True)),
                  paths=dict(zip(rs,steps,strict=True)),graph=graph)
    source,report["distinct"] = return_rows(graph,[s for group in steps for s in group])
    files = {k:(HERE/(k+".lean")).read_text() for k in plan["local"]}
    files["ReturnRows"] = source
    print(report["counts"],report["helpers"],report["distinct"],flush=True)
    seal(args,plan["report"],files,tables,report,plan["imports"],plan["negative"])


def exit_index(report,returns,join):
    graph = json.loads(returns["graph.json"])
    paths = json.loads(returns["paths.json"])
    labels = join["labels.json"]
    check((report["support"],report["calls"],report["unchecked"])==(872,11235,398),"return graph")
    source = run_checker("reconciliation/exit_index",[],
        [serialized(sorted(graph)),serialized(list(paths.items())),labels,
         (HERE/"exit_index/ExitIndex.lean.in").read_bytes()])
    # Reconstruct the independent parent module in the same caller order.
    steps = [paths[k][i] for k,i,_ in json.loads(labels)]
    original,count = return_rows(graph,steps)
    check(original.encode()==returns["ReturnRows.lean"] and count==261,"summary order")
    return source.decode()


def count_table(mode,parts,template):
    # The two keyed parents must be in exactly the header order.
    # Preserve the authenticated member order when passing them to Makoto.
    packet = b"["+b",".join(parts)+b"]"
    return run_checker("reconciliation/count_chain",[mode],
                       [packet,(HERE/"count_chain"/template).read_bytes()]).decode()


def sources(stage, args):
    plan = STAGES[stage]
    parents,reports = {},{}
    inherited = []
    for key,pin in plan["parents"].items():
        folder = getattr(args,key,None)
        if folder is None:
            folder = args.inner/key
        reports[key],data = pinned(folder,pin)
        parents[key] = data
        if stage != "lookup" or key == "execution":
            inherited.extend((k[:-5],v.decode()) for k,v in data.items() if k.endswith(".lean"))
    local = []
    if stage == "completion":
        local.append(("ExitIndex",exit_index(reports["returns"],parents["returns"],parents["join"])))
    local.extend((name,(HERE/(name+".lean")).read_text()) for name in plan["local"])
    if stage == "chain":
        parts = [parents["join"]["headers.json"],parents["effects"]["calls.json"],
                 parents["paths"]["events.json"],parents["returns"]["paths.json"]]
        local.append(("ChainRows",count_table("chain",parts,"ChainRows.lean.in")))
    if stage == "lookup":
        local.append(("EffectLookupRows",lookup_source(json.loads(parents["join"]["headers.json"]),
                                                      json.loads(parents["values"]["targets.json"]))))
    return combine(stage,inherited,local)


def selected(args,plan):
    import terminal_boot
    files = {}
    for name,pin in plan["parents"].items():
        _,data = pinned(getattr(args,name),pin)
        for path,raw in data.items():
            if path.endswith(".lean"):
                check(files.setdefault(path[:-5],raw.decode())==raw.decode(),"module drift")
    for name,pin in plan["enable"].items():
        files[name] = read(args.enable/(name+".lean"),4<<20,pin).decode()
    source = (HERE/"InnerSelected.lean").read_text()
    files["InnerSelected"] = source
    tree = args.packet/"inputs/new/arm-v9.4-a"
    text = "\n".join(read(tree/k,12<<20,h).decode() for k,h in abi.source.pin.arm(tree,"new")[0]["inputs"])
    names,_,_ = terminal_boot.feature_source(text)
    features = json.loads(native("features",source,json.dumps(names)))
    summary = dict(**plan["parents"],enable=plan["enable"],features=features,groups=64,sites=176)
    seal(args,plan["report"],files,{},summary,plan["imports"],plan["negative"])


def locations(source):
    return json.loads(run_checker("reconciliation/operand_audit",["selectors"],[source.encode()]))


def supplement(args,plan):
    (name,pin), = plan["parents"].items()
    info,data = pinned(getattr(args,name),pin)
    files = {k[:-5]:v.decode() for k,v in data.items() if k.endswith(".lean")}
    check(len(files)==plan["modules"] and validate(files,info["logs"])==plan["audited"],name+" archive")
    if args.stage=="extension":
        inputs = {k:json.loads(data[k+".json"]) for k in ("rows","calls")}
        calls = json.loads(run_checker("reconciliation/operand_audit",["extension"],[serialized(inputs)]))
    else:
        source = files["RemainingEffectRows"]
        calls = locations(source)
        for before,after in (("target4,696","target4,697"),("target20,4018","target20,4017"),
                             ("chunk0 :","chunk1 :")):
            check(before in source,"missing control")
            try:
                locations(source.replace(before,after,1))
            except ValueError as exc:
                check("invalid operand proof" in str(exc),"unexpected selector failure")
                continue
            raise ValueError("accepted changed location "+before)
    for module in plan["local"]:
        files[module] = (HERE/(module+".lean")).read_text()
    summary = dict(parent=pin,calls=len(calls),**plan["summary"])
    seal(args,plan["report"],files,{"calls":calls},summary,plan["imports"],plan["negative"],
         jobs=args.jobs or 2,label=plan["label"])


BINDINGS = HERE/"binding_tables"


def argument_proofs(args,plan):
    parent = STAGES["selectors"]["report"]
    info,data = pinned(args.selectors,parent)
    files = {k[:-5]:v.decode() for k,v in data.items() if k.endswith(".lean")}
    check(len(files)==104 and validate(files,info["logs"])==759,"selectors archive")
    raw = read(args.ranges/"formals.json",1<<20,plan["formals"])
    for i in range(4):
        changed = json.loads(raw)
        changed[0][i] = changed[0][i]+1 if i<3 else "datasize"
        check(digest(serialized(changed))!=plan["formals"],"accepted changed argument request")
    rows = run_checker("reconciliation/binding_tables",["arguments"],
        [raw,data["OperandCorpus.lean"],data["ScalarCorpus.lean"],
         (BINDINGS/"witnesses.json").read_bytes(),(BINDINGS/"ArgumentRows.lean.in").read_bytes()])
    for name in plan["local"]:
        files[name] = rows.decode() if name=="ArgumentRows" else (HERE/(name+".lean")).read_text()
    summary = dict(parent=parent,inputs=plan["formals"],locations_checked=4,calls=662,programs=216,
                   formulas=38,positions=len(json.loads(raw)))
    seal(args,plan["report"],files,{},summary,plan["imports"],plan["negative"],{"formals.json":raw},
         jobs=args.jobs or 2,label=plan["label"])


def policy_proofs(args,plan):
    from integrated_build import Policy as policy
    parent = STAGES["lookup"]["report"]
    _,data = pinned(args.effects/"lookup",parent)
    files = {k[:-5]:v.decode() for k,v in data.items() if k.endswith(".lean")}
    check(len(files)==89,"lookup modules")
    model,_,_,rules = policy.inputs(args.packet,args.arm)
    _,code = policy.source(args.packet)
    values = abi.compare_enum("Constraint",code,model.decode())
    choices = serialized(dict(values=values,rules=rules,fallback=policy.FALLBACK))
    output = run_checker("reconciliation/binding_tables",["policy"],
        [choices,data["ObservationRows.lean"],data["ExecutionRepliesRows.lean"],
         (BINDINGS/"choice.json").read_bytes()])
    rows,size,body = output.split(b"\n",2)
    files.update(ObservationRows=body[:int(size)].decode(),ExecutionRepliesRows=body[int(size):].decode())
    for name in plan["local"]:
        files[name] = (HERE/(name+".lean")).read_text()
    summary = dict(parent=parent,policy=policy.REPORT,decoders=3909,calls=11235,targets=2573,modules=len(files))
    seal(args,plan["report"],files,dict(replies=json.loads(rows)),summary,plan["imports"],plan["negative"])


def options(doc,names):
    p = argparse.ArgumentParser(description=doc)
    for k in names:
        p.add_argument("--"+k,type=Path,required=True)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--out",type=Path)
    mode.add_argument("--archive",type=Path)
    p.add_argument("--lean-bin",type=Path)
    p.add_argument("--jobs",type=int,choices=range(1,5),default=3)
    return p.parse_args()


SITE_TABLES = HERE/"site_tables"


def site_checker(mode,*data):
    return run_checker("reconciliation/site_tables",[mode],data)


def site_rows(name,values):
    template = (SITE_TABLES/("Inner"+name+"Rows.lean.in")).read_bytes()
    return site_checker(name.lower(),serialized(values),template).decode()


def site_split(operands,raw):
    parents = {k:pinned(operands/k,SITE_PARENTS[k])[1] for k in ("closure","writes","scalar")}
    scalar = parents["scalar"]["ScalarCorpus.lean"]
    check(scalar==raw["ScalarCorpus.lean"],"scalar parent")
    guards = site_checker("shapes",scalar)
    closure = parents["closure"]
    scanned = site_checker("scan",closure["programs.json"],closure["locations.json"],
                           parents["writes"]["traces.json"],guards)
    data = [json.loads(blob) for blob in (scanned,raw["labels.json"],raw["sites.json"])]
    return json.loads(site_checker("split",serialized(data)))


def site_coverage(operands,raw,bound):
    bits,_,_ = site_split(operands,raw)
    template = (SITE_TABLES/"InnerCoverageRows.lean.in").read_bytes()
    return site_checker("coverage",bound["partition.json"],template,raw["labels.json"],
                        raw["sites.json"],serialized(bits)).decode()


def site_sources(*bundles):
    files = {}
    for bundle in bundles:
        for name,body in bundle.items():
            if name.endswith(".lean"):
                check(files.setdefault(name[:-5],body.decode())==body.decode(),"conflicting module")
    return files


def plain_sites(a):
    report,raw = pinned(a.join,JOIN_REPORT)
    check(report["model"]==abi.dec.MODEL and report["parents"]["sites"]==SITE_REPORT,
          "incompatible join")
    bits,good,remaining = site_split(a.operands,raw)
    files = site_sources(raw)
    files["InnerPlain"] = (HERE/"InnerPlain.lean").read_text()
    files["InnerPlainRows"] = site_rows("Plain",bits)
    info = dict(model=abi.dec.MODEL,join=JOIN_REPORT,available=len(good),remaining=len(remaining),
                programs=sum(v for u,v in bits),gated=sum(v and not u for u,v in bits),
                assumptions=Counter(k for *_,checks in remaining for k in checks))
    return files,dict(available=good,remaining=remaining,verdicts=bits),info


def resolve_sites(mode,prior,joined,early,extra,data=None):
    data = data or {}
    events = list(json.loads(early["events.json"]).items())
    labels,table = [json.loads(joined[k+".json"]) for k in ("labels","sites")]
    inputs = [json.loads(prior["remaining.json"]),labels,table,events,
              *[data.get(k,[]) for k in ("programs","locations","traces")],extra]
    output = site_checker("resolve-"+mode,serialized(inputs),early["PathRows.lean"])
    return json.loads(output)


def guarded_sites(a):
    j,jd = pinned(a.join,JOIN_REPORT)
    p,pd = pinned(a.plain,STAGES["plain"]["report"])
    _,ed = pinned(a.paths,PATH_REPORT)
    check(j["model"]==p["model"]==abi.dec.MODEL and p["join"]==JOIN_REPORT,"parents")
    files = site_sources(jd,pd,ed)
    records,remaining = resolve_sites("guards",pd,jd,ed,json.loads(jd["headers.json"]))
    files["InnerGuarded"] = (HERE/"InnerGuarded.lean").read_text()
    files["InnerGuardedRows"] = site_rows("Guarded",records)
    info = dict(model=abi.dec.MODEL,parents=dict(join=JOIN_REPORT,plain=STAGES["plain"]["report"],
                paths=PATH_REPORT),guards=Counter(row[4] for row in records),remaining=len(remaining))
    return files,dict(guards=records,remaining=remaining),info


def availability_inputs(a,previous,operands):
    parent,raw = pinned(getattr(a,previous),STAGES[previous]["report"])
    files = site_sources(raw)
    _,early = pinned(a.paths,PATH_REPORT)
    check(parent["model"]==abi.dec.MODEL and early["PathRows.lean"]==files["PathRows"].encode(),
          "parent mismatch")
    data = {}
    for kind in operands:
        _,bundle = pinned(a.operands/kind,(SITE_PARENTS|STAGES["closure"]["parents"])[kind])
        check(site_sources(bundle).items() <= files.items(),"operand parent")
        for key in ("programs","locations","traces","calls","rules"):
            if key+".json" in bundle:
                data[key] = json.loads(bundle[key+".json"])
    _,joined = pinned(a.operands/"sites",SITE_REPORT)
    if previous=="builtin":
        check(site_sources(joined).items() <= files.items(),"site parent")
    return files,raw,joined,early,data


def builtin_sites(a):
    files,raw,joined,early,data = availability_inputs(a,"guarded",("closure","helpers"))
    site_checker("rules",serialized(data["rules"]),files["HelperRows"].encode())
    records,remaining = resolve_sites("helpers",raw,joined,early,list(data["calls"].items()),data)
    for name in ("InnerBuiltin","InnerBuiltinCells","InnerBuiltinPaths"):
        files[name] = (HERE/(name+".lean")).read_text()
    files["InnerBuiltinRows"] = site_rows("Builtin",records)
    info = dict(model=abi.dec.MODEL,guarded=STAGES["guarded"]["report"],sites=SITE_REPORT,
                conditions=Counter(row[4] for row in records),remaining=len(remaining))
    return files,dict(covered=records,remaining=remaining),info


def reply_sites(a):
    files,raw,joined,early,data = availability_inputs(a,"builtin",("closure","writes"))
    records,_ = resolve_sites("replies",raw,joined,early,[],data)
    for name in ("InnerMasks","InnerReplies","InnerReplyCells"):
        files[name] = (HERE/(name+".lean")).read_text()
    files["InnerReplyRequests"] = site_checker("library",files["ExecutionWritesRows"].encode(),
        (SITE_TABLES/"InnerReplyRequests.lean.in").read_bytes()).decode()
    files["InnerReplyRows"] = site_rows("Reply",records)
    parents = dict(paths=PATH_REPORT,sites=SITE_REPORT,
                   **{k:STAGES[k]["report"] for k in ("builtin","plain","guarded")})
    pages = [json.loads(joined[k+".json"]) for k in ("labels","sites")]
    for name,key in (("plain","available"),("guarded","guards"),("builtin","covered")):
        _,bundle = pinned(getattr(a,name),parents[name])
        check(site_sources(bundle).items() <= files.items(),"changed predecessor")
        pages.append(json.loads(bundle[key+".json"]))
    found = json.loads(site_checker("partition",serialized([*pages,records])))
    info = dict(model=abi.dec.MODEL,parents=parents,sites=len(found),direct=sum(z[-1]=="direct" for z in found),
                modes=Counter(r[4] for r in records),decoders=len({r[0] for r in records}),
                programs=len({r[3] for r in records}),histories=len({t for r in records for t in r[7]}))
    return files,dict(covered=records,partition=found),info


def availability(a,plan):
    tree = a.packet/"inputs/new/arm-v9.4-a"
    for name,digest in abi.source.pin.arm(tree,"new")[0]["inputs"]:
        read(tree/name,12<<20,digest)
    read(a.arm/"compiler/fixed/arm-v9.4-a/c/armv9.c",512<<20,abi.dec.MODEL)
    pinned(a.root/"execution-dimensions",DIMENSION_REPORT)
    if a.stage=="plain":
        result = plain_sites(a)
        message = "Discharged operand availability for 10,495 sites."
    elif a.stage=="guarded":
        result = guarded_sites(a)
        message = "Verified 71 additional guarded sites under their machine requirements."
    elif a.stage=="builtin":
        result = builtin_sites(a)
        message = "Verified helper availability at 330 additional sites, including 299 unconditional cases."
    else:
        result = reply_sites(a)
        message = "Verified 339 reply sites and the complete 11,235-site availability partition."
    seal(a,plan["report"],*result,plan["imports"],plan["negative"])
    print(message)


def invocation(args,plan):
    files,parents = {},{}
    for key,pin in plan["parents"].items():
        _,data = pinned(getattr(args,key),pin)
        parents[key] = data
        for k,v in data.items():
            if k.endswith(".lean"):
                check(files.setdefault(k[:-5],v.decode())==v.decode(),"conflicting "+k)
    pinned(args.operands/"sites",SITE_REPORT)
    for name in plan["local"]:
        check(name not in files,"duplicate entry import")
        files[name] = (HERE/(name+".lean")).read_text()
    check("InnerCoverageRows" not in files,"duplicate proof source")
    files["InnerCoverageRows"] = site_coverage(args.operands,parents["join"],parents["replies"])
    return files


def expansion_sources(args,events):
    tree = args.packet/"inputs/new/arm-v9.4-a"
    data = {k:read(tree/k,12<<20,h).decode() for k,h in abi.source.pin.arm(tree,"new")[0]["inputs"]}
    files = {k:data[k] for k in abi.source.INSTRUCTIONS}
    _,callers = abi.source_syntax(files)
    selectors = abi.dec.read_source(files)
    _,dispatch = pinned(args.arm/"compiler/formals",abi.dec.REPORT)
    bound = json.loads(dispatch["bindings.json"])
    model = read(args.arm/"compiler/fixed/arm-v9.4-a/c/armv9.c",512<<20,abi.dec.MODEL)
    spans = abi.census.index(model)
    _,c,_ = immediate_sources("\n".join(data.values()),model,spans)
    check('sail_assert(zcbz3461, "src/v8_base.sail:4032.22-4032.23")' in c["UsingAArch32"],
          "wrong assertion")
    records = {}
    for k in events:
        body = callers[k][2]
        emitted = model[spans[k]]
        if "AdvSIMDExpandImm(" not in body:
            check(b"zAdvSIMDExpandImm(" not in emitted,"unmatched generated expansion")
            continue
        spec = selectors[k]
        fields = dict(zip(spec.args,spec.slices,strict=True))
        check(bound[k]["slices"]==list(map(list,spec.slices)) and
              abi.head(emitted.decode(),k)[0]==", ".join("uint64_t "+abi.encode(n) for n in fields),
              "invalid header")
        records[k] = body,emitted.decode(),fields
    return records


def decoder_flow(args,plan):
    rs,_,_,_,_ = decoder_corpus(args,source=False)
    _,data = pinned(args.paths,PATH_REPORT)
    order = json.loads(data["events.json"])
    inputs = []
    generated = syntax("c",[d.target for d in rs.values()])
    for (key,decoder),(label,event),pair in zip(rs.items(),order.items(),generated,strict=True):
        flow = target_flow(pair,{})
        events = observed_c(flow,decoder.generated)
        inputs.append([key,flow.lines,events,label,event,decoder.code])
    output = run_checker("reconciliation/decoder_flow",["audit"],[serialized(inputs)])
    rows,totals,controls = json.loads(output)
    results = dict(zip(rs,rows,strict=True))
    files = {k:(HERE/(k+".lean")).read_text() for k in plan["local"]}
    report = dict(paths=PATH_REPORT,totals=Counter(totals),controls=controls)
    print(report["totals"],flush=True)
    seal(args,plan["report"],files,dict(flow=results),report,plan["imports"],plan["negative"])


COUNT_REPORT = STAGES["effects"]["report"]
COUNT_CONFIG = json.loads((HERE/"reply_tables/counts.json").read_bytes())
COUNT_ABI,COUNT_PRE,COUNT_POST,COUNT_TRAPS = (
    (HERE/"count_trials"/(k+".c.in")).read_bytes() for k in ("ABI","PRE","POST","TRAPS"))


def count_check(mode,payload):
    return json.loads(run_checker("reconciliation/count_sites",[mode],[serialized(payload)]))


def count_sources(text,model,spans):
    fixed = COUNT_CONFIG["fixed"]
    names = COUNT_CONFIG["shared"]+list(fixed)
    source = run_checker("reconciliation/reply_tables",["count-source"],
                         [serialized([names,fixed]),text.encode()])
    return json.loads(source),{k:model[spans["z"+k]].decode() for k in names}


def count_checks(sail,c):
    names = COUNT_CONFIG["shared"]
    return helper_reply("counts",[helper_program(sail,names,False,"count-prepare"),
        helper_program(c,names+list(COUNT_CONFIG["fixed"]),True,"count-prepare")])


def count_harness(model,rows,calls):
    import terminal_boot as native
    return run_checker("reconciliation/count_trials",["harness"],
        [serialized([rows,calls]),model,native.reset.abi(model).encode(),
         COUNT_ABI,COUNT_PRE,COUNT_POST,COUNT_TRAPS])


def count_cases(rows,banks):
    raw = run_checker("reconciliation/count_trials",["cases"],[serialized([rows,banks])])
    header,body = raw.split(b"\n",1)
    split,counts = json.loads(header)
    check(0<split<len(body),"trial split")
    groups = count_check("groups",[[r["source"] for r in rows],counts])
    return body[:split],body[split:],groups


def count_traps(data):
    check(run_checker("reconciliation/count_trials",["traps"],[data])==b"65\n",
          "unexpected trap count")


def count_source_effect(text):
    return run_checker("reconciliation/vector_reader",["count-s"],[text.encode()]).decode()


def count_generated_effect(key,text,parameters):
    typ,args,ins = helper_c(key,text)
    data = serialized([parameters,typ,args,ins])
    return json.loads(run_checker("reconciliation/vector_reader",["count-c"],[data]))


def count_target(key,decl,c,sig):
    params = sig["parameters"]
    return count_check("target",[key,decl.pattern,decl.body,c,params,sig["finite"],
        count_source_effect(decl.body),count_generated_effect(key,c,params)])


def count_bindings(rows,parent,info,sites):
    check(all(parent[k]==sites[k] for k in ("ExecutionRows.lean","ExecutionOperands.lean")),
          "wrong operands")
    parts = [serialized(rows),parent["positions.json"],info,sites["labels.json"],sites["sites.json"]]
    return json.loads(run_checker("reconciliation/count_sites",["bindings"],
                                  [b"["+b",".join(parts)+b"]"]))


def count_inputs(a):
    import terminal_boot as native
    _,parent = pinned(a.root/"execution-operands",base.REPORT)
    report,sites = pinned(a.operands/"sites",SITE_REPORT)
    _,doc = pinned(a.arm/"compiler/execution-formals",abi.REPORT)
    sigs = json.loads(doc["signatures.json"])
    check(report["signatures"]==abi.REPORT and report["model"]==abi.dec.MODEL==native.MODEL,
          "different model")
    tree = a.packet/"inputs/new/arm-v9.4-a"
    pins = abi.source.pin.arm(tree,"new")[0]["inputs"]
    files = {k:read(tree/k,12<<20,p).decode() for k,p in pins}
    decls,_ = abi.source_syntax(files)
    model = read(a.arm/"compiler/fixed/arm-v9.4-a/c/armv9.c",512<<20,abi.dec.MODEL)
    spans = abi.census.index(model)
    selected = count_check("catalog",[[k,decls[k].body,model[spans[k]].decode()] for k in sigs])
    rows,examples = [],[]
    for k in selected:
        c = model[spans[k]].decode()
        row = count_target(k,decls[k],c,sigs[k])
        rows.append(row)
        examples.append([row["source"],decls[k].body,c])
    bodies = count_sources("\n".join(files.values()),model,spans)
    calls = count_bindings(rows,parent,doc["sites.json"],sites)
    return parent,rows,calls,bodies,examples,count_harness(model,rows,calls)


def count_controls(rows,examples,bodies):
    rejected = Counter()
    for i,source,label,changed in count_check("mutations",examples):
        row = rows[i]
        try:
            if source:
                count_source_effect(changed)
            else:
                op,*_ = count_generated_effect(row["target"],changed,row["parameters"])
                check(op==row["source"],"wrong operation")
        except ValueError:
            rejected[label] += 1
        else:
            raise ValueError("accepted "+label)
    sail,c = bodies
    for key,before,after in COUNT_CONFIG["controls"]:
        check(before in c[key] and before!=after,"empty control "+key)
        changed = {**c,key:c[key].replace(before,after,1)}
        try:
            count_checks(sail,changed)
        except ValueError:
            rejected[key] += 1
        else:
            raise ValueError("accepted "+key)
    return rejected


def count_proofs(a,plan):
    import terminal_boot as native
    parent,rows,calls,bodies,examples,driver = count_inputs(a)
    banks,stats = count_checks(*bodies)
    edits = count_controls(rows,examples,bodies)
    check(sum(edits.values())==281 and stats["lanes"]==1860 and stats["flags"]==214,
          "different controls or helper coverage")
    inputs,expected,groups = count_cases(rows,banks)
    runtime = base.runtime(a.packet)
    files = {k:parent[k+".lean"].decode() for k in ("ExecutionOperands","ExecutionRows")}
    for k in ("InnerEffects","InnerArguments"):
        files[k] = (HERE/(k+".lean")).read_text()
    files["InnerRows"] = count_table("effects",[serialized(calls),serialized(banks)],"InnerRows.lean.in")
    if a.archive:
        previous = json.loads(read(a.archive/"report.json",1<<20,plan["report"]))
        program,logs = previous["executable"],previous["logs"]
        trapped = read(a.archive/"traps.bin",1<<20)
        raw = read(a.archive/"observed.bin",16<<20)
    else:
        data,program = native.run(a.packet,a.object,a.gmp.resolve(),a.clang.resolve(),driver,inputs)
        split = 65*(10+32)*8
        trapped,raw = data[:split],data[split:]
        with TemporaryDirectory() as tmp:
            logs = base.dispatch_audit.replay(files,Path(tmp)/"proof",a.lean_bin.resolve(),1)
    count_traps(trapped)
    check(raw==expected and len(raw)==8110080,"different native observations")
    audited = validate(files,logs)
    check(audited==129,"different number of dependencies")
    data = {k+".lean":v.encode() for k,v in files.items()}
    data.update({"targets.json":serialized([r["target"] for r in rows]),
                 "rows.json":serialized(rows),"calls.json":serialized(calls),
                 "counts.json":serialized(banks),"observed.bin":raw,
                 "traps.bin":trapped,"effects.c":driver})
    report = dict(model=abi.dec.MODEL,object=native.OBJECT,signatures=abi.REPORT,
                  operands=base.REPORT,sites=SITE_REPORT,runtime=digest(serialized(runtime)),
                  targets=len(rows),calls=len(calls),programs=len({c[4] for c in calls}),
                  modes=Counter(r["source"] for r in rows),native=groups,inputs=digest(inputs),
                  disabled=64,syndrome="0x66000000",
                  executable=program,controls=edits,helper_stats=stats,
                  bodies=[{k:digest(v.encode()) for k,v in pair.items()} for pair in bodies],
                  audited=audited,logs=logs,files={k:digest(v) for k,v in data.items()})
    data["report.json"] = abi.serialize(report,pretty=True)
    publish(a,plan["report"],data)
    print("Checked 64 SVE count targets at 176 sites, 89600 native results,"
          " 64 disabled comparisons, 281 controls and 129 proof dependencies.",plan["report"])


ENABLE = HERE/"enable_matrix"
ENABLE_FIELDS = (ENABLE/"fields.json").read_bytes()
ENABLE_EXITS = ("AArch64_TakeException","AArch64_TakeExceptionInDebugState","EndOfInstruction")
ENABLE_READS = ("EDSCR_read","ThisInstrAddr","ExceptionSyndrome")


def enable_check(mode,values,*inputs):
    return run_checker("reconciliation/enable_boundary",[mode],[serialized(values),*inputs])


def enable_bodies(text,model,spans):
    names = [*STAGES["enable"]["helpers"],*ENABLE_EXITS,*ENABLE_READS]
    c = {k:model[spans["z"+k]].decode() for k in names}
    getters = [[bank,key,low,width,model[spans["z_get_"+bank+"_Type_"+key]].decode()]
               for bank,parts in json.loads(ENABLE_FIELDS).items() for key,(low,width) in parts.items()]
    template = (HERE/"enable_boundary/getter.c.in").read_bytes()
    sail,fields = json.loads(enable_check("project",[names,getters],text.encode(),template))
    return sail,c,fields


def enable_boundary(s,c):
    source = [s[k] for k in ENABLE_READS]
    reads = [helper_c("z"+k,c[k]) for k in ENABLE_READS[:2]]
    enable_check("boundary",[*source,c["EDSCR_read"],c["ExceptionSyndrome"],*reads])


def enable_transfers(s,c):
    rows = [[s[k],helper_c("z"+k,c[k])[2]] for k in reversed(ENABLE_EXITS)]
    return json.loads(enable_check("exits",rows))


def enable_matrix(mode,*parts):
    return run_checker("reconciliation/enable_matrix",[mode],parts)


def enable_programs(s,c,cases=b"[]"):
    source,generated = [],[]
    for key in STAGES["enable"]["helpers"]:
        source.append([key,helper_sail(key,s[key],":enable-s")])
        _,params,body = helper_c("z"+key,c[key])
        generated.append([key,[[n for _,n in params],body]])
    raw = run_checker("reconciliation/enable_decisions",[],[
        ENABLE_FIELDS,cases,serialized(source),serialized(generated)])
    return json.loads(raw)


def enable_projection(s,c):
    left,right = enable_programs(s,c,enable_matrix("cases"))
    columns = [left[0],right[0]]
    roots = {k:[cell[0],right[1][k][0]] for k,cell in left[1].items()}
    counts = {k:cell[1] for k,cell in left[1].items()}
    check(len(left[0])==173 and sum(counts.values())==2146 and
          counts["CheckSVEEnabled"]==1871,"wrong path domain")
    expect = enable_matrix("observations",serialized(left[2]))
    lean = enable_matrix("table",serialized([columns,roots,json.loads(ENABLE_FIELDS)]),
        (ENABLE/"selectors.json").read_bytes(),(ENABLE/"EnableRows.lean.in").read_bytes()).decode()
    return left[0],roots,counts,expect,lean


def enable_controls(s,c):
    edits = []
    for lang,key,before,after in STAGES["enable"]["controls"]:
        a,b = dict(s),dict(c)
        dst = a if lang=="Sail" else b
        check(before in dst[key],"unused mutation "+key)
        dst[key] = dst[key].replace(before,after)
        try:
            if key in ENABLE_EXITS:
                enable_transfers(a,b)
            else:
                enable_programs(a,b)
        except ValueError:
            edits.append([lang,key,before,after])
        else:
            raise ValueError("accepted "+key+" "+before)
    return edits


def enable_inputs(a):
    import terminal_boot as native
    report,parent = pinned(a.effects,COUNT_REPORT)
    check(report["model"]==abi.dec.MODEL==native.MODEL and
          report["operands"]==base.REPORT and report["sites"]==SITE_REPORT,"effects profile")
    _,old = pinned(a.root/"execution-operands",base.REPORT)
    _,sites = pinned(a.operands/"sites",SITE_REPORT)
    check(all(old[k]==sites[k]==parent[k] for k in ("ExecutionRows.lean","ExecutionOperands.lean")),
          "different operand sources")
    run_checker("reconciliation/enable_decisions",["--sites"],
                [sites["labels.json"],parent["calls.json"],parent["targets.json"]])
    tree = a.packet/"inputs/new/arm-v9.4-a"
    docs = [read(tree/k,12<<20,pin).decode() for k,pin in abi.source.pin.arm(tree,"new")[0]["inputs"]]
    model = read(a.arm/"compiler/fixed/arm-v9.4-a/c/armv9.c",512<<20,abi.dec.MODEL)
    programs = enable_bodies("\n".join(docs),model,abi.census.index(model))
    driver = enable_matrix("harness",model,COUNT_ABI,native.reset.abi(model).encode(),
                           (ENABLE/"el3.c.in").read_bytes())
    return parent,programs,driver


def enable_proofs(a,plan):
    import terminal_boot as native
    parent,(s,c,fields),driver = enable_inputs(a)
    enable_boundary(s,c)
    exits = enable_transfers(s,c)
    nodes,roots,counts,expect,lean = enable_projection(s,c)
    check(len(fields)==17,"field count")
    edits = enable_controls(s,c)
    files = site_sources(parent)
    files["InnerEnable"] = (HERE/"InnerEnable.lean").read_text()
    files["EnableRows"] = lean
    if a.archive:
        old = json.loads(read(a.archive/"report.json",1<<20,plan["report"]))
        logs,program = old["logs"],old["executable"]
        raw = read(a.archive/"el3.bin",1<<20)
    else:
        raw,program = native.run(a.packet,a.object,a.gmp.resolve(),a.clang.resolve(),driver,b"")
        with TemporaryDirectory() as tmp:
            logs = base.dispatch_audit.replay(files,Path(tmp)/"proof",a.lean_bin.resolve(),1)
    check(expect==raw and len(raw)==768,"EL3 outcomes")
    check(validate(files,logs)==138,"proof inventory")
    data = {k+".lean":v.encode() for k,v in files.items()}
    data.update({"el3.bin":raw,"el3.c":driver,"targets.json":parent["targets.json"],
                 "calls.json":parent["calls.json"],"graph.json":serialized([nodes,roots]),
                 "fields.json":serialized(fields)})
    report = dict(effects=COUNT_REPORT,sites=SITE_REPORT,model=abi.dec.MODEL,
                  object=native.OBJECT,executable=program,runtime=digest(serialized(
                      base.runtime(a.packet))),targets=64,calls=176,el3=24,
                  paths=counts,nodes=len(nodes),exits=exits,controls=edits,
                  bodies=[{k:digest(v.encode()) for k,v in part.items()} for part in (s,c)],
                  audited=138,logs=logs,files={k:digest(v) for k,v in data.items()})
    data["report.json"] = abi.serialize(report,pretty=True)
    publish(a,plan["report"],data)
    print("Checked 2146 demand paths, 24 EL3 outcomes, 15 controls and 138 proof dependencies.",plan["report"])


SYSTEM = HERE/"system_access"


def system_check(mode,*parts):
    return run_checker("reconciliation/system_access",[mode],parts)


def system_rules(s,c):
    gate = "AArch64_CheckSystemAccess"
    run_checker("reconciliation/compiler_views",["mapping"],[(SYSTEM/"gate.c.in").read_bytes(),c[gate].encode()])
    programs = [serialized(helper_c("z"+k,c[k])) for k in ("CheckTransactionalSystemAccess","BranchTargetCheck")]
    return json.loads(system_check("inspect",serialized(s),serialized(c),*programs,
                      (SYSTEM/"profile.json").read_bytes(),(SYSTEM/"gate.sail").read_bytes()))


def system_controls(s,c,controls):
    for lang,k,x,y in controls:
        a,b = dict(s),dict(c)
        dst = a if lang=="Sail" else b
        check(x in dst[k],"unused edit "+x)
        dst[k] = dst[k].replace(x,y)
        try:
            system_rules(a,b)
        except ValueError:
            continue
        raise ValueError("accepted "+k+" "+x)


def system_proofs(a,plan):
    import terminal_boot as native
    spec = json.loads((SYSTEM/"profile.json").read_bytes())
    parent = STAGES["requests"]["report"]
    _,requests = pinned(a.requests,parent)
    tree = a.packet/"inputs/new/arm-v9.4-a"
    text = "\n".join(read(tree/k,12<<20,h).decode() for k,h in abi.source.pin.arm(tree,"new")[0]["inputs"])
    model = read(a.arm/"compiler/fixed/arm-v9.4-a/c/armv9.c",512<<20,abi.dec.MODEL)
    spans = abi.census.index(model)
    s = {k:native.sail_function(k,text) for k in spec["names"]}
    c = {k:model[spans["z"+k]].decode() for k in spec["names"]}
    keys = int(system_check("keys",serialized([native.sail_function("ImpDefBool",text),
               model[spans["zImpDefBool"]].decode(),model[spans["z__IMPDEF_boolean"]].decode()])))
    table = system_rules(s,c)
    system_controls(s,c,spec["controls"])
    source = s["CheckTransactionalSystemAccess"].encode()
    header,outcomes = system_check("matrix",source).split(b"\n",1)
    counts = json.loads(header)
    skip,expected = outcomes[:131072],outcomes[131072:]
    driver = system_check("driver",model,COUNT_ABI,native.reset.abi(model).encode(),(SYSTEM/"driver.c.in").read_bytes())
    if a.archive:
        exe = json.loads(read(a.archive/"report.json",1<<20,plan["report"]))["executable"]
        raw = read(a.archive/"observed.bin",2<<20)
    else:
        raw,exe = native.run(a.packet,a.object,a.gmp.resolve(),a.clang.resolve(),driver,skip)
    check(raw==expected and len(raw)==1015808,"native permission outcomes")
    files = {k[:-5]:bs.decode() for k,bs in requests.items() if k.endswith(".lean")}
    files["InnerSystem"] = (HERE/"InnerSystem.lean").read_text()
    files["SystemRows"] = system_check("lean",source,(SYSTEM/"SystemRows.lean.in").read_bytes()).decode()
    report = dict(requests=parent,model=abi.dec.MODEL,object=native.OBJECT,executable=exe,
                  controls=spec["controls"],strings=keys,classes=counts,native=len(raw),
                  bodies=[{k:digest(v.encode()) for k,v in body.items()} for body in (s,c)])
    print(counts,keys,len(spec["controls"]),len(raw),exe,flush=True)
    seal(a,plan["report"],files,dict(rules=table),report,spec["imports"],spec["negative"],
         blobs={"driver.c":driver,"observed.bin":raw,"skip.bin":skip})


PRIMITIVES = HERE/"primitive_sites"


def primitive_route(sources,model,spans):
    import top_control as top
    import top_variant
    import thumb_condition
    modes = (PRIMITIVES/"modes.json").read_bytes()
    _,_,expected,names = json.loads(modes)
    abi.census.correspond(expected.encode(),model[spans["zUsingAArch32"]])
    run_checker("reconciliation/register_paths",["a64"],[
        (HERE/"register_paths/modes.json").read_bytes(),model[spans["zHaveAArch64"]]])
    trees,links = [],[]
    for name in names:
        sail = top.lower(name,top.source(sources["src/fetch.sail"],name),False)[0]
        c = top_variant.live.lower(name,model[spans["z"+name]].decode())[0]
        if name=="__InstructionExecute":
            links = [thumb_condition.links(t) for t in (sail,c)]
        else:
            trees.append([name,sail,c])
    return json.loads(run_checker("reconciliation/primitive_sites",["route"],[
        serialized([trees,links]),sources["src/v8_base.sail"].encode(),modes]))


def primitive_projection(args):
    parents = dict(replies=STAGES["availability"]["report"],paths=PATH_REPORT,
                   **{k:STAGES[k]["report"] for k in ("trials","guarded","builtin")})
    _,raw = pinned(args.replies,parents["replies"])
    files = {k[:-5]:v.decode() for k,v in raw.items() if k.endswith(".lean")}
    parts = {"replies":json.loads(raw["covered.json"])}
    for key,doc in (("paths","events"),("guarded","guards"),("builtin","covered")):
        _,other = pinned(getattr(args,key),parents[key])
        check(all(files[n[:-5]].encode()==v for n,v in other.items() if n.endswith(".lean")),"parent")
        parts[key] = json.loads(other[doc+".json"])
    trial,td = pinned(args.operands/"trials",parents["trials"])
    expected,modules,_,_ = scalar_answers()
    scalar_compare(td["observed.bin"],expected)
    for k,src in modules.items():
        check(files.setdefault(k,src)==src and src.encode()==td[k+".lean"],"scan proof")
    driver,ids = scalar_driver(args.packet,args.arm,args.root)
    check(ids==trial["bodies"] and driver==td["scalar.c"],"trial harness")
    _,bindings = pinned(args.arm/"compiler/formals",abi.dec.REPORT)
    bound = json.loads(bindings["bindings.json"])
    tree = args.packet/"inputs/new/arm-v9.4-a"
    sources = {k:read(tree/k,12<<20,h).decode() for k,h in abi.source.pin.arm(tree,"new")[0]["inputs"]}
    _,bodies = abi.source_syntax(sources)
    model = read(args.arm/"compiler/fixed/arm-v9.4-a/c/armv9.c",512<<20,abi.dec.MODEL)
    spans = abi.census.index(model)
    projection = primitive_route(sources,model,spans)
    pages = [parts[k] for k in ("guarded","builtin","replies")]
    tickets = [json.loads(raw["partition.json"]),pages,list(parts["paths"])]
    selected = json.loads(run_checker("reconciliation/primitive_sites",["tickets"],[serialized(tickets)]))
    facts = []
    for _,k,i,_,_,_,mode in selected:
        b = bound[k]
        target,actuals,source = bodies[k]
        code = model[spans[k]].decode()
        if mode=="imm5":
            scalar_guard("imm5",source,code)
        facts.append([b["group"],b["tag"],target,actuals[i],source,code,abi.head(code,k)[0],
                      b["slices"],parts["paths"][k][2]])
    header,lean = run_checker("reconciliation/primitive_sites",["bind"],[
        serialized([selected,facts]),(PRIMITIVES/"InnerPrimitiveRows.lean.in").read_bytes()]).split(b"\n",1)
    groups = json.loads(header)
    files["InnerPrimitive"] = (HERE/"InnerPrimitive.lean").read_text()
    files["InnerPrimitiveRows"] = lean.decode()
    info = dict(model=abi.dec.MODEL,parents=parents,dispatch=abi.dec.REPORT,decoders=len(groups),
                sites=Counter(r[-1] for r in selected),trials=ids)
    return files,dict(selected=selected,groups=groups,route=projection),info


def path_inputs(args):
    rs,info,files,model,spans = decoder_corpus(args)
    write_feature(files["src/impdefs.sail"])
    end,fail,setter = (model[spans[k]].decode() for k in
                       ("zEndOfInstruction","zUnreachable","zSetBTypeCompatible"))
    definitions = [return_observation(end),next(syntax("expand",[end])).splitlines()[6],fail,setter]
    run_checker("reconciliation/decoder_paths",["special"],[
        serialized(definitions),"\n".join(files.values()).encode(),
        files["src/builtins.sail"].encode(),files["src/v8_base.sail"].encode()])
    enums = dict(info["enums"])
    text = model.decode()
    for name in ("Constraint","SecurityState","Feature"):
        enums[name] = abi.compare_enum(name,files["src/v8_base.sail"],text)
    tags = {abi.encode(v):(ty,i) for ty,vs in enums.items() for i,v in enumerate(vs)}
    check(len(tags)==sum(map(len,enums.values())),"ambiguous constructor")
    _,ls = pinned(args.lengths,LENGTH_REPORT)
    _,ret = pinned(args.returns,STAGES["returns"]["report"])
    return rs,tags,ls,json.loads(ret["throws.json"])


def condition_flow(q):
    writes = {key:[[[w.line,w.operation,w.operands] for w in rows],
                   q.refresh.get(key,()),q.declared.get(key,())]
              for key,rows in q.rows.items()}
    return [q.widths,writes,q.paths,q.lines]


def condition_inputs(decoder,scans):
    s,q = decoder_bindings(decoder.source,decoder.fields,scans,predicates=True)
    return q,[condition_flow(q),decoder.fields,s.bindings,s.initial,s.paths]


def condition_run(mode,records,tags=None):
    if not records:
        return []
    files = [b"".join(map(serialized,records))]
    if tags is not None:
        files.append(serialized(tags))
    raw = run_checker("reconciliation/predicate_terms",[mode],files)
    rows = [json.loads(line) for line in raw.splitlines()]
    check(len(rows)==len(records),"predicate batch length")
    return rows


def path_controls(rs,edits):
    def reject(label,op):
        try:
            op()
        except (KeyError,ValueError,StopIteration):
            return label
        raise ValueError("accepted "+label)
    code = next(d.code for d in rs.values() if 'throw(Error_See("' in d.body and
                "if (have_exception)" in d.code and "zError_See(&" in d.code)
    original = return_observation(code,transfers=True)
    tests = []
    for before,after in edits:
        check(before in code,"no such transfer")
        changed = code.replace(before,after,1)
        tests.append(reject(before,lambda:check(
            return_observation(changed,transfers=True)==original,"changed transfer")))
    def branch(other):
        key = "zdecode_ABS_Z_P_Z__"
        decoder = rs[key]
        c = decoder.code.replace("zHaveSME(UNIT)",other)
        scans = next(lexical([decoder.body],[c]))
        s,q = decoder_bindings(decoder.body,decoder.fields,scans)
        pairs = aligned_events(key,decoder,q,changed=True)
        condition_run("aligned",[[condition_flow(q),decoder.fields,s.bindings,s.initial,
                                  s.paths,pairs[:1]]])
    branch("zHaveSME(UNIT)")
    tests.append(reject("feature operand",lambda:branch("zHaveSVE(UNIT)")))
    tests.append(reject("FP16",lambda:write_feature("function HaveFP16Ext() = false\n")))
    tests.append(reject("non-covering cases",lambda:coverage(["0b00","0b01","0b11"])))
    return tests


def path_projection(decoders,tags,ls,throws):
    selection = json.loads(ls["paths.json"])
    checks,defaults = {},{}
    for k,i,j,m in json.loads(ls["assertions.json"]):
        if i==m:
            checks.setdefault(k,[]).append([i,j])
    for k,i in json.loads(ls["unreachable.json"]):
        defaults.setdefault(k,[]).append(i)
    check(sum(map(len,checks.values()))==75 and sum(map(len,defaults.values()))==58,"selector assertions")
    erased = erased_arms(decoders)
    inputs,stats = [],Counter()
    # The lexical records include every C statement. Keep them in bounded batches.
    keys = list(decoders)
    for pos in range(0,len(keys),96):
        batch = keys[pos:pos+96]
        records = []
        scans = lexical([decoders[k].source for k in batch],[decoders[k].target for k in batch])
        for k,scan in zip(batch,scans,strict=True):
            decoder = decoders[k]
            q,context = condition_inputs(decoder,scan)
            pairs = aligned_events(k,decoder,q,erased=erased[k])
            records.append([*context,pairs])
        rows = condition_run("projection",records,tags)
        for k,context,details in zip(batch,records,rows,strict=True):
            messages = []
            for (a,b),detail in zip(context[-1],details,strict=True):
                ((kind,v),left,n),((other,y),right,m) = a,b
                messages.append([kind,v,n,left,other,y,m,right,detail])
                stats[kind] += 1
            info = selection.get(k)
            if info is not None:
                info = [info[x] for x in ("offset","gated","count","guards")]
            tail = decoders[k].source.rsplit("execute_",1)[1].partition("\n")[2]
            inputs.append([k,tail,info,throws[k],messages,checks.get(k,[]),defaults.get(k,[])])
    settings = (HERE/"inner_events/events.json").read_bytes()
    rows = json.loads(run_checker("reconciliation/decoder_paths",["all"],[serialized(inputs),settings]))
    keys,raw = write_checker("paths",[row for row,_ in rows]).split(b"\n",1)
    expressions = json.loads(keys)
    data = json.loads(run_checker("reconciliation/decoder_paths",["table"],[
        serialized([list(decoders),rows,expressions])]))
    report = dict(totals=stats,expressions=len(expressions),oracles=contracts([expressions])[0],
                  erasures=Counter(a[0] for _,meta in rows for a in meta[1]),
                  returns=STAGES["returns"]["report"],lengths=LENGTH_REPORT)
    return raw.decode(),data,report


def path_proofs(args,plan):
    rs,tags,ls,throws = path_inputs(args)
    raw,data,report = path_projection(rs,tags,ls,throws)
    report["mutations"] = path_controls(rs,plan["controls"])
    modules = {key[:-5]:v.decode() for key,v in ls.items() if key.endswith(".lean")}
    modules.update(InnerPaths=(HERE/"InnerPaths.lean").read_text(),PathRows=raw)
    print(report["totals"],report["expressions"],flush=True)
    seal(args,plan["report"],modules,data,report,plan["imports"],plan["negative"])


def observation(mode,data,*inputs):
    return run_checker("reconciliation/observations",[mode],[serialized(data),*inputs])


def observation_choices(text,c,body,oracles):
    names = ["zundefined_Constraint","z__UNKNOWN_Constraint","zConstrainUnpredictable"]
    default = abi.compare_enum("Constraint",text,c)[0]
    return json.loads(observation("choices",[oracles,[body(k) for k in names],default],
                                  text.encode(),c.encode()))


def observation_gate(base,code):
    flow = target_flow(next(syntax("c",[code])),{})
    events,reads = [],[]
    for (kind,value),guard,_ in observed_c(flow)[1:]:
        (name,line,side), = guard
        events.append([kind,value,side])
        reads.append([name,line])
    terms, = condition_run("compiled",[["mops",condition_flow(flow),reads]])
    branches = [[*event,term] for event,term in zip(events,terms,strict=True)]
    tests = [return_observation(code),branches]
    return json.loads(observation("gate",tests,base,code.encode()))


def observation_module(aliases,constants,getters,mops):
    refs,defs = expressions("terms",[term for term,_ in mops])
    tests = [[refs[freeze(term)],span] for term,span in mops]
    template = HERE/"observations/ObservationRows.lean.in"
    return observation("render",[list(aliases.items()),list(constants.items()),getters,tests],
                       defs.encode(),template.read_bytes()).decode()


def observation_projection(args):
    import terminal_boot as features
    parent,archive = pinned(args.paths,PATH_REPORT)
    oracles = parent["oracles"]
    events = json.loads(archive["events.json"])
    tree = args.packet/"inputs/new/arm-v9.4-a"
    files = {k:read(tree/k,12<<20,h) for k,h in abi.source.pin.arm(tree,"new")[0]["inputs"]}
    text = b"\n".join(files.values())
    model = read(args.arm/"compiler/fixed/arm-v9.4-a/c/armv9.c",512<<20,abi.dec.MODEL)
    inventory,_ = features.feature_bodies(text,model)
    wrappers = json.loads(inventory)[2]
    spans = abi.census.index(model)
    def body(k):
        return model[spans[k]].decode()
    base = files["src/v8_base.sail"]
    constants = observation_choices(text.decode(),model.decode(),body,oracles)
    fields = json.loads((HERE/"observations/fields.json").read_bytes())
    raw = [body(f"z_get_{reg}_Type_{field}") for reg,field in fields]
    getters = json.loads(observation("getters",[fields,raw],base))
    code = body("zCheckMOPSEnabled")
    program = observation_gate(base,code)
    errors = []
    for label,before,after in STAGES["observe"]["controls"]:
        changed = code.replace(before,after,1)
        check(changed!=code,"empty mutation")
        try:
            observation_gate(base,changed)
        except ValueError:
            errors.append(label)
        else:
            raise ValueError("accepted "+label)
    inputs = [oracles,wrappers,events,getters,list(constants.items()),contracts([program])[0]]
    aliases,remaining,others = json.loads(observation("summary",inputs))
    report = dict(paths=PATH_REPORT,wrappers=len(aliases),indices=len(set(aliases.values())),
                  open_reads=remaining,other_helpers=Counter(others),mutations=errors)
    data = dict(aliases=aliases,constants=constants,getters=getters,mops=program)
    modules = {p[:-5]:v.decode() for p,v in archive.items() if p.endswith(".lean") and p!="PathRows.lean"}
    for name in ("InnerObserve","FeatureBank"):
        modules[name] = (HERE/(name+".lean")).read_text()
    modules["ObservationRows"] = observation_module(**data)
    return modules,data,report


def request_module(calls):
    terms = [arg for row in calls for arg in row[-1]]
    keys,defs = write_checker("terms",terms).split(b"\n",1)
    raw = run_checker("reconciliation/request_sites",["render"],[
        serialized([calls,json.loads(keys)]),defs,(HERE/"request_sites/RequestRows.lean.in").read_bytes()])
    summary,lean = raw.split(b"\n",1)
    return json.loads(summary),lean.decode()


def request_proofs(args,plan):
    _,raw = pinned(args.paths,PATH_REPORT)
    _,obs = pinned(args.observe,STAGES["observe"]["report"])
    events = json.loads(raw["events.json"])
    rs,tags,_,_ = path_inputs(args)
    inputs,contexts = [],{}
    for k,decoder in rs.items():
        rows = events[k][2]
        aligned = []
        if any(action[0]=="helper" for _,_,_,action in rows):
            scan = next(lexical([decoder.source],[decoder.target]))
            q,contexts[k] = condition_inputs(decoder,scan)
            aligned = [[[ty,v,n],[z,y,m]] for ((ty,v),_,n),((z,y),_,m)
                       in aligned_events(k,decoder,q)]
        inputs.append([k,rows,aligned])
    selected = run_checker("reconciliation/request_sites",["select"],[serialized(inputs)])
    rows = json.loads(selected)
    records = [[*contexts[k],[parsed,ys,n,m]] for k,_,_,_,ys,parsed,n,m in rows]
    terms = condition_run("arguments",records,tags)
    calls = [[*row[:5],args] for row,args in zip(rows,terms,strict=True)]
    summary,lean = request_module(calls)
    summary["counts"] = Counter(summary["counts"])
    files = {k[:-5]:v.decode() for k,v in obs.items() if k.endswith(".lean")}
    files.update({k:(HERE/(k+".lean")).read_text() for k in plan["local"]})
    files["RequestRows"] = lean
    report = dict(paths=PATH_REPORT,observe=STAGES["observe"]["report"],**summary,
                  oracles=contracts([[t for row in calls for t in row[-1]]])[0])
    print(report,flush=True)
    seal(args,plan["report"],files,dict(requests=calls),report,plan["imports"],plan["negative"])


def expansion_proofs(args,plan):
    check(bool(args.out)==bool(args.lean_bin),"use --lean-bin with --out")
    files,parts = {},[]
    deps = ((args.guarded,STAGES["guarded"]["report"]),(args.requests,STAGES["requests"]["report"]),
            (args.paths,PATH_REPORT),(args.operands/"helpers",STAGES["helpers"]["report"]))
    for src,pin in deps:
        _,part = pinned(src,pin)
        parts.append(part)
        for k,v in part.items():
            if k.endswith(".lean"):
                check(files.setdefault(k[:-5],v.decode())==v.decode(),"different "+k)
    guards,request,paths,helper = parts
    _,prior = pinned(args.root/"execution-operands",base.REPORT)
    check(prior["ExecutionOperands.lean"]==helper["ExecutionOperands.lean"],"other operands")
    calls = json.loads(request["requests.json"])
    check(request["RequestRows.lean"].decode()==request_module(calls)[1],"wrong requests module")
    events = json.loads(paths["events.json"])
    payload = dict(guards=json.loads(guards["guards.json"]),requests=calls,events=events,
                   positions=json.loads(helper["positions.json"]),rules=json.loads(helper["rules.json"]),
                   records=expansion_sources(args,events))
    result = run_checker("reconciliation/expand_requests",[],[
        serialized(payload),(HERE/"expand_requests/ExpandRows.lean.in").read_bytes()])
    header,lean = result.split(b"\n",1)
    rows,shapes,edits = json.loads(header)
    files["InnerExpand"] = (HERE/"InnerExpand.lean").read_text()
    files["ExpandRows"] = lean.decode()
    if args.archive:
        logs = json.loads(read(args.archive/"report.json",1<<20,plan["report"]))["logs"]
    else:
        with TemporaryDirectory() as tmp:
            logs = base.dispatch_audit.replay(files,Path(tmp)/"proof",args.lean_bin.resolve(),3)
    audited = validate(files,logs)
    check(audited==394,"different declaration inventory")
    data = {k+".lean":v.encode() for k,v in files.items()}
    data.update({"expansions.json":serialized(rows),"shapes.json":serialized(shapes)})
    report = dict(model=abi.dec.MODEL,helpers=STAGES["helpers"]["report"],paths=PATH_REPORT,
                  requests=STAGES["requests"]["report"],guarded=STAGES["guarded"]["report"],operands=base.REPORT,
                  controls=edits,calls=len(rows),shapes=len(shapes),a32=22,a64=5,
                  audited=audited,logs=logs,files={k:digest(v) for k,v in data.items()})
    data["report.json"] = serialized(report)
    publish(args,plan["report"],data)
    print("Checked 27 expansion requests, 81 edits and 394 proof dependencies.",plan["report"])


REPLY_PROGRAMS = json.loads((HERE/"reply_tables/programs.json").read_bytes())


def helper_reply(mode,value):
    return json.loads(run_checker("reconciliation/reply_tables",[mode],[serialized(value)]))


def reply_program(raw,compiled,mask):
    """Feed the shared helper grammar to the native interpreters."""
    config = REPLY_PROGRAMS
    if mask:
        names = config["masks"] if compiled else config["masks"][:1]
    else:
        names = config["both"]+(config["extra"] if compiled else [])
    return helper_program(raw,names,compiled,"prepare")


@lru_cache(maxsize=192)
def helper_tree(name,text,compiled):
    target = None
    if compiled:
        typ,pairs,body = helper_c("z"+name,text)
        if typ=="void":
            check(pairs and pairs[0][0].endswith("*"),"missing result pointer")
            target = pairs[0][1]
            pairs = pairs[1:]
        params = tuple(n for _,n in pairs)
    else:
        params,body = helper_sail(name,text)
    return name,params,body,target


def helper_program(raw,names,compiled,mode=None):
    bodies = [raw[name] for name in names]
    if mode:
        bodies = helper_reply(mode,[[name,raw[name],compiled] for name in names])
    return [helper_tree(name,text,compiled) for name,text in zip(names,bodies,strict=True)]


def paired_helpers(mode,sail,c):
    return helper_reply(mode,[helper_program(sail,sail,False),helper_program(c,c,True)])


def paired_masks(sail,c):
    return helper_reply("masks",[reply_program(sail,False,True),reply_program(c,True,True)])


def reply_banks(sail,c,enums):
    return helper_reply("banks",[reply_program(sail,False,False),reply_program(c,True,False),enums])


def reply_controls(sail,c):
    rules = REPLY_PROGRAMS["controls"]
    changes = helper_reply("mutations",[sail,c,rules])
    controls = []
    for n,((label,side,key,*_),changed) in enumerate(zip(rules,changes,strict=True)):
        raw = (sail,c)[side]
        compiled,mask = bool(side),key=="DecodeBitMasks"
        helper_reply("probe",[n,reply_program(raw,compiled,mask)])
        try:
            mutant = reply_program({**raw,key:changed},compiled,mask)
            helper_reply("probe",[n,mutant])
        except ValueError:
            controls.append(label)
        else:
            raise ValueError("accepted "+label)
    return controls


def reply_inputs(packet,arm):
    tree = packet/"inputs/new/arm-v9.4-a"
    files = {k:read(tree/k,12<<20,h) for k,h in abi.source.pin.arm(tree,"new")[0]["inputs"]}
    model = read(arm/"compiler/fixed/arm-v9.4-a/c/armv9.c",512<<20,abi.dec.MODEL)
    config = REPLY_PROGRAMS
    primitives = json.loads((HERE/"reply_rows/primitives.json").read_bytes())
    names = config["both"]+["DecodeBitMasks"]
    source,enums = json.loads(run_checker("reconciliation/reply_rows",["sources"],[
        serialized([names,primitives]),files["src/v8_base.sail"],files["src/stubs.sail"],
        b"\n".join(files.values()),model]))
    spans = abi.census.index(model)
    keys = sorted(set(source) | set(config["extra"]) | set(config["masks"]) | {"HighestSetBit"})
    c = {k:model[spans["z"+k]].decode() for k in keys}
    abi.census.correspond(scalar_scan(True).encode(),c["HighestSetBit"].encode())
    return source,c,enums


def write_feature(text):
    run_checker("reconciliation/write_traces",["feature"],[text.encode()])


def write_runtime(packet):
    with TemporaryDirectory() as tmp:
        stage = Path(tmp)/"lib"
        base.release.stage_library(packet/"inputs/releases/sail-0.19.tbz",stage)
        source = read(stage/"sail.c",2<<20,base.C_HASH)
    run_checker("reconciliation/write_traces",["runtime"],[source])
    return base.C_HASH


def write_defaults(model,spans,names,enums):
    rows = []
    for name in sorted(names):
        k = name.removeprefix("zundefined_").replace("zz","z")
        rows.append([k,model[spans[name]].decode(),abi.encode(enums[k][0])])
    return json.loads(write_checker("defaults",rows))


def write_controls(sample):
    src,code,fields,x,y,i,tags = sample
    tests = []
    def reject(name,fn):
        try:
            fn()
        except ValueError:
            tests.append(name)
            return
        raise ValueError("accepted control "+name)
    def project(s,c):
        scan = next(lexical([s],[c]))
        sail,target = decoder_bindings(s,fields,scan)
        row = write_inputs(sail,target,fields,[(x,y,i,[x,y,"ReduceOp","enum zReduceOp"])])
        condition_run("writes",[row],tags)
    for name,side,changed in json.loads(write_checker("edits",[src,code])):
        pair = [src,code]
        pair[side] = changed
        reject(name,lambda:project(*pair))
    reject("FP16 disabled",lambda:write_feature("function HaveFP16Ext() = false\n"))
    reject("incomplete match",lambda:coverage(["0b00","0b01","0b11"]))
    no = ("num",0)
    reject("uninitialized",lambda:projected([(((no,no),(no,no),(no,no)),("integer",))]))
    check(len(tests)==9,"missing guarded write controls")
    return tests


def local_reads(sail,fields,scalar):
    # A decoder can contain unsupported expressions in unrelated assignments.
    # Preserve the missing tree explicitly so any traversal into it fails.
    trees = {}
    for key in sail.bindings:
        try:
            trees[key] = sail.expression(key)
        except ValueError:
            trees[key] = None
    lines = {k:[row[1] for row in v] for k,v in sail.paths.items() if k!="#calls"}
    return [fields,SCALAR_CONSTANTS,trees,lines,scalar]


def write_bindings(group,results):
    queries = [query for _,_,query in group if query is not None]
    readers = iter(json.loads(write_checker("consumers",queries)))
    programs,checks = [],[]
    for (_,decoder,query),rows in zip(group,results,strict=True):
        k,refs,sail,c,fields,body,code = decoder
        uses = defaultdict(list)
        if query is not None:
            for key,*arguments in next(readers):
                uses[key].append(arguments)
        check(set(uses)=={x for i,j,x,*_ in refs if j<0},"selector domain")
        for (i,j,x,y,a,b),row in zip(refs,rows,strict=True):
            entries,vals,ty = row[:3]
            if j>=0:
                check(row[3]==[a,b],"different history")
            else:
                writes = [[sl,cl] for _,sl,cl,*_ in entries]
                tag = [v.line for v in c.rows.get("ztagchecked",[])]
                checks.append([x,y,writes,uses[x],c.lines,tag])
            programs.append((k,i,j,x,y,sail,c,entries,vals,ty,uses.get(x)))
    check(next(readers,None) is None,"extra local reads")
    prefixes = iter(json.loads(write_checker("prefixes",checks)))
    for k,i,j,x,y,sail,c,entries,vals,ty,consumers in programs:
        prefix = None
        if j<0:
            cl,n = next(prefixes)
            prefix = [k,x,y,n,len(vals),cl,consumers]
            entries,vals = entries[:n],vals[:n]
        yield k,i,j,x,y,sail,c,entries,vals,ty,prefix
    check(next(prefixes,None) is None,"extra prefix")


def write_audit(packet,arm,root):
    from itertools import islice
    request,scalar = defaultdict(list),defaultdict(list)
    for k,i,j,x,y,label,a,b,family in open_positions(arm,root):
        if family == "scalar":
            scalar[k].append((i,j,x,a))
        if a[0]=="writes":
            request[k].append((i,j,x,y,a,b))
    records, _ = scalar_records(packet, arm, root)
    for k,x,y in scalar_binding("guarded", records):
        request[k].append((0,-1,x,y,None,None))

    parent,docs = pinned(arm/"compiler/execution-formals",abi.REPORT)
    sites,signatures = [json.loads(docs[f+".json"]) for f in ("sites","signatures")]
    _,forms = pinned(arm/"compiler/formals",abi.dec.REPORT)
    slices = json.loads(forms["bindings.json"])
    tree = packet/"inputs/new/arm-v9.4-a"
    files = {k:read(tree/k,12<<20,h).decode()
             for k,h in abi.source.pin.arm(tree,"new")[0]["inputs"]}
    write_feature(files["src/impdefs.sail"])
    _,bodies = abi.source_syntax(files)
    dec = abi.dec.read_source({k:files[k] for k in abi.source.INSTRUCTIONS})
    model = read(arm/"compiler/fixed/arm-v9.4-a/c/armv9.c",512<<20,abi.dec.MODEL)
    spans = abi.census.index(model)
    enums = parent["enums"].copy()
    enums["Constraint"] = json.loads(run_checker("reconciliation/write_traces",["constraints"],
        [files["src/v8_base.sail"].encode(),model]))
    tags = {abi.encode(tag):(ty,n) for ty,names in enums.items() for n,tag in enumerate(names)}
    check(len(tags)==sum(map(len,enums.values())),"ambiguous tags")
    sample = None

    def histories():
        nonlocal sample
        keys = sorted(request)
        scans = lexical([bodies[k][2] for k in keys],[model[spans[k]].decode() for k in keys])
        for k,scan in zip(keys,scans,strict=True):
            refs = request[k]
            target,actuals,body = bodies[k]
            expected = sites[k]
            check(target==expected["target"] and actuals==
                  [xs for xs,_,_ in expected["calls"]]+expected["pruned"],"changed call")
            code = model[spans[k]].decode()
            emitted = abi.CALL.findall(code)
            shape = dec[k]
            check(abi.dec.shape(shape.args)==shape.pattern and
                  slices[k]["slices"]==list(map(list,shape.slices)),"decoder fields")
            fields = dict(zip(map(abi.encode,shape.args),shape.slices,strict=True))
            params,_ = abi.head(code,k)
            check(params==", ".join("uint64_t "+y for y in fields),"field order")
            sail,c = decoder_bindings(body,fields,scan)
            local_names = {x for i,j,x,*_ in refs if j<0}
            uses = local_reads(sail,fields,scalar[k]) if local_names else None
            parameters = signatures[target]["parameters"]
            queries = []
            for i,j,x,y,a,b in sorted(refs):
                if j>=0:
                    check(emitted[i][2].split(", ")[j]==y and actuals[i][j]==x,"wrong slot")
                queries.append((x,y,i,parameters[j] if j>=0 else None))
                if k=="zdecode_fminnmp_advsimd_pair_aarch64_instrs_vector_reduce_fp_maxnm_sisd" and x=="op":
                    sample = body,code,fields,x,y,i,tags
            record = write_inputs(sail,c,fields,queries)
            yield record,(k,sorted(refs),sail,c,fields,body,code),uses

    def resolved():
        scans = histories()
        while group := list(islice(scans,128)):
            results = condition_run("histories",[record for record,_,_ in group],tags)
            yield from write_bindings(group,results)

    inventory,prefixes = [],[]
    records = resolved()
    while batch := list(islice(records,128)):
        traces = projected([(vals,ty) for *_,vals,ty,prefix in batch])
        gates = {}
        for (k,i,j,x,y,sail,c,entries,vals,ty,prefix),(trace,needs) in zip(batch,traces,strict=True):
            if trace[0]:
                sg = sail.paths["#calls"][i][0][0]
                cg = c.paths[c.calls[i]][0]
                check(sg[0]=="ConditionPassed()" and sg[2] and cg[2],"ungated call")
                gates[k,i] = c,cg[:2]
            if prefix is not None:
                prefixes.append(prefix)
            inventory.append([k,i,j,x,y,entries,trace,needs])
        reads = [[k,condition_flow(c),[gate]] for (k,_),(c,gate) in gates.items()]
        check(all(row==[["condition"]] for row in condition_run("compiled",reads)),"ungated call")

    bindings,locals_,elided,programs,initial = json.loads(write_checker("inventory",inventory))
    positions = [r[:3] for r in bindings]
    check(len(set(map(tuple,positions)))==2810 and len(set(tuple(r[:3]) for r in locals_))==576,
          "coverage")
    stale = sum(n<m for k,x,y,n,m,*_ in prefixes)
    check(stale==68,"pre-write reads")
    erasures = Counter(freeze(e) for e in elided)
    starts = Counter(r[6][2][0] for r in inventory)
    types = Counter(programs[r[5]][1][0] for r in bindings)
    replies = Counter(name for r in bindings for name in r[6])
    report = dict(stale_controls=stale,local_uses=sum(len(r[-1]) for r in prefixes),
                  model=abi.dec.MODEL,dispatch=abi.dec.REPORT,signatures=abi.REPORT,
                  operands=base.REPORT,dimensions=DIMENSION_REPORT,runtime=write_runtime(packet),
                  enum_defaults=write_defaults(model,spans,initial,enums),
                  calls=len({(k,i) for k,i,_ in positions}),decoders=len({r[0] for r in positions}),
                  all_decoders=len(request),positions=len(positions),locals=len(locals_),
                  programs=len(programs),alternatives=sum(len(r[-1]) for r in bindings),
                  kinds=types,starts=starts,helpers=replies,controls=write_controls(sample),
                  with_replies=sum(bool(r[-2]) for r in bindings),
                  helper_values=sum(any(n!="ConditionPassed" for n in r[-2]) for r in bindings),
                  elisions=sorted(erasures.items()))
    products = dict(prefixes=prefixes,bindings=bindings,positions=positions,locals=sorted(locals_),traces=programs)
    _,table = expressions("writes",[programs,sorted(erasures)])
    return report,products,table


def write_proofs(args,plan):
    report,products,table = write_audit(args.packet,args.arm,args.root)
    _,parent = pinned(args.root/"execution-operands",base.REPORT)
    files = dict(ExecutionOperands=parent["ExecutionOperands.lean"].decode(),
                 ExecutionWrites=(HERE/"ExecutionWrites.lean").read_text(),
                 ExecutionWritesRows=table)
    data = {k+".json":abi.serialize(body) for k,body in products.items()}
    data.update({k+".lean":body.encode() for k,body in files.items()})
    if args.archive:
        logs = json.loads(read(args.archive/"report.json",1<<20,plan["report"]))["logs"]
    else:
        check(args.lean_bin,"supply --lean-bin for fresh proof replay")
        with TemporaryDirectory() as stage:
            logs = base.dispatch_audit.replay(files,Path(stage)/"proof",args.lean_bin.resolve(),1)
    report.update(audited=base.dispatch_audit.verified(files,logs),logs=logs,
                  files={k:digest(v) for k,v in data.items()})
    data["report.json"] = abi.serialize(report,pretty=True)
    publish(args,plan["report"],data)
    print("Verified 2,810 guarded arguments and 576 local dependencies.",plan["report"])


def helper_rows(mode,*inputs):
    return run_checker("reconciliation/reply_rows",["helper-"+mode],inputs)


def immediate_sources(text,model,index):
    keys = REPLY_PROGRAMS["immediate"]
    sail,orders = json.loads(helper_rows("sources",serialized(keys),text.encode(),model))
    check(list(orders)==REPLY_PROGRAMS["immediate_enums"],"unexpected immediate enums")
    c = {k:model[index["z"+k]].decode() for k in keys+REPLY_PROGRAMS["immediate_extra"]}
    abi.census.correspond((HERE/"reply_rows/reserved.c.in").read_bytes(),
                          model[index["zReservedEncoding"]])
    return sail,c,orders


def helper_width(body,code,fixed):
    templates = (HERE/"reply_rows/width_blocks.json").read_bytes()
    pair = helper_rows("fixed" if fixed else "scalable",serialized([body,code]),templates)
    expected,actual = json.loads(pair)
    abi.census.correspond(expected.encode(),actual.encode())


def helper_writers(rows,decoders):
    trace = base
    contexts,records,checked = {},[],set()
    for row in rows:
        k,i,j,x,y,kind,expr,_ = row
        body,fields,types,code = decoders[k]
        if k not in contexts:
            s = trace.Sail(body)
            widths = {abi.encode(name):n for name,(_,n) in fields.items()}
            contexts[k] = s,trace.Target(code,widths|s.widths),widths
        s,t,widths = contexts[k]
        if kind=="anonymous":
            bound = "anonymous"
            source,actual = trace.trace(s,t,x,y,i)
        else:
            bound = trace.named_binding(s,t,x,y,i,widths)
            source,actual = trace.named_tree(s,t,x,y,i)
        op = expr[0]
        extra = None
        if op=="undefined":
            extra = s.bindings[x]
        elif op=="undefined_enum":
            extra = s.initial[x]
        elif op=="simd_imm":
            extra = code
        elif op=="asl":
            extra = [s.bindings["is_unsigned"],t.tree("zis_unsigned",t.calls[i]),code]
        elif op=="vfp_imm":
            fixed = expr[2]==["id","datasize"]
            if (k,fixed) not in checked:
                helper_width(body,code,fixed)
                checked.add((k,fixed))
            if not fixed:
                extra = [s.expression("esize"),t.tree("zesizze",t.calls[i])]
        records.append([row,bound,source,actual,types[j],fields,extra])
    return records


def helper_controls(sail,c,decoders):
    results = {}
    def reject(label,fn,*args):
        try:
            fn(*args)
        except ValueError as e:
            results[label] = str(e).split(":")[0]
        else:
            raise ValueError("accepted mutation "+label)
    rules = json.loads((HERE/"reply_tables/immediate_edits.json").read_bytes())
    changes = helper_reply("immediate-edits",[sail,c,rules])
    for (label,side,key,*_),text in zip(rules,changes,strict=True):
        pair = [sail,c]
        pair[side] = {**pair[side],key:text}
        reject(label,paired_helpers,"immediates",*pair)
    fixed = next(v for k,v in decoders.items() if k.startswith("zdecode_fmov_float_imm"))
    scalable = decoders["zdecode_FDUP_Z_I__"]
    for key,case,bit in (("fixed_width",fixed,"0b10"),("scalable_width",scalable,"0b00")):
        body,_,_,code = case
        check(bit in body and bit in code,"inactive width mutation")
        reject("Sail "+key,helper_width,body.replace(bit,"0b01",1),code,case is fixed)
        reject("C "+key,helper_width,body,code.replace(bit,"0b01",1),case is fixed)
    return results


def helper_inputs(packet,arm,root):
    import terminal_boot as bank
    rows = [r[:8] for r in open_positions(arm,root) if r[8] == "helpers"]
    check(len(rows) == 372 and len({r[0] for r in rows}) == 236,"wrong helper set")
    _,files = pinned(arm/"compiler/execution-formals",abi.REPORT)
    signatures = json.loads(files["signatures.json"])
    sites = json.loads(files["sites.json"])
    _,dispatch = pinned(arm/"compiler/formals",abi.dec.REPORT)
    slices = json.loads(dispatch["bindings.json"])
    inputdir = packet/"inputs/new/arm-v9.4-a"
    data = {k:read(inputdir/k,12<<20,h).decode()
            for k,h in abi.source.pin.arm(inputdir,"new")[0]["inputs"]}
    source = "\n".join(data.values())
    check(source.count("function HaveFP16Ext() = true\n") == 1,"unexpected FP16 helper")
    instr = {k:data[k] for k in abi.source.INSTRUCTIONS}
    _,callers = abi.source_syntax(instr)
    selectors = abi.dec.read_source(instr)
    model = read(arm/"compiler/fixed/arm-v9.4-a/c/armv9.c",512<<20,abi.dec.MODEL)
    spans = abi.census.index(model)
    features = json.loads(read(root/"feature-bank/report.json",1<<20,bank.FEATURES))
    check(source.count("function HaveAArch32() = true\n") == 1 and
          features["model"] == abi.dec.MODEL and
          features["features"][4:8] == ["FEAT_AA64EL"+str(i) for i in range(4)],"A64 feature order")
    for key in ("zIsFeatureImplemented","znum_of_Feature"):
        check(digest(model[spans[key]]) == features["fragments"][key],"feature helper "+key)
    for key,pin in features["modules"].items():
        read(root/"feature-bank"/(key+".lean"),2<<20,pin)
    helpers = immediate_sources(source,model,spans)
    decoders = {}
    for k in sorted(set(r[0] for r in rows)):
        target,xs,body = callers[k]
        original = sites[k]
        check(target == original["target"] and
              xs == [a for a,_,_ in original["calls"]]+original["pruned"],"unbound site")
        entry = selectors[k]
        check(abi.dec.shape(entry.args) == entry.pattern and
              slices[k]["slices"] == list(map(list,entry.slices)),"dispatch input")
        fields = dict(zip(entry.args,entry.slices,strict=True))
        code = model[spans[k]].decode()
        check(abi.head(code,k)[0] == ", ".join("uint64_t "+abi.encode(n) for n in fields),
              "wrong decoder entry")
        types = [a[3] for a in signatures[target]["parameters"]]
        decoders[k] = body,fields,types,code
    return rows,helpers,decoders,model


def helper_proofs(a,plan):
    import terminal_boot as bank
    runtime = base.runtime(a.packet)
    rows,helpers,decoders,model = helper_inputs(a.packet,a.arm,a.root)
    sail,c,orders = helpers
    records = helper_writers(rows,decoders)
    enum,imm,visits = paired_helpers("immediates",sail,c)
    template = (HERE/"reply_rows/HelperRows.lean.in").read_bytes()
    rules,fixed,choices,source = json.loads(helper_rows("render",
        serialized([records,orders,enum,imm]),template))
    edits = helper_controls(sail,c,decoders)
    check(len(edits)==30,"missing helper controls")
    positions = [list(r[:3]) for r in rows]
    counts = Counter(r[6][0] for r in rows)
    _,old = pinned(a.root/"execution-operands",base.REPORT)
    files = {k:(HERE/(k+".lean")).read_text() for k in ["ExecutionOperands","ExecutionHelpers"]}
    check(files["ExecutionOperands"].encode() == old["ExecutionOperands.lean"],"changed base proof")
    files["HelperRows"] = source
    harness = trial_driver("helpers",model,bank.reset.abi(model))
    projection = serialized([orders,enum,imm])
    expected = run_checker("reconciliation/operand_trials",["wires"],[projection])
    if a.archive:
        prior = json.loads(read(a.archive/"report.json",1<<20,plan["report"]))
        logs,program = prior["logs"],prior["executable"]
        observed = read(a.archive/"observed.bin",1<<20)
    else:
        observed,program = bank.run(a.packet,a.object,a.gmp.resolve(),a.clang.resolve(),harness,b"")
        with TemporaryDirectory() as tmp:
            logs = base.dispatch_audit.replay(files,Path(tmp)/"proof",a.lean_bin.resolve(),1)
    check(expected == observed,"wrong native helper observation")
    audited = base.dispatch_audit.verified(files,logs)
    check(audited == 41,"incomplete proofs")
    data = {name+".lean":text.encode() for name,text in files.items()}
    data.update({"positions.json":serialized(positions),"choices.json":serialized(choices),
                 "deterministic.json":serialized(fixed),"observed.bin":observed,
                 "helpers.c":harness,"rules.json":serialized(rules),"projection.json":projection})
    report = dict(model=abi.dec.MODEL,operands=base.REPORT,signatures=abi.REPORT,
                  dimensions=DIMENSION_REPORT,bindings=abi.dec.REPORT,features=bank.FEATURES,
                  object=bank.OBJECT,executable=program,runtime=digest(serialized(runtime)),
                  bodies=digest(serialized([sail,c])),counts=counts,
                  decoders=len(decoders),calls=len({(k,i) for k,i,_ in positions}),
                  deterministic=len(fixed),choices=len(choices),positions=len(positions),
                  rules=len(set(rules)),controls=edits,changed_trees=len(rows),
                  statements=dict(sail=visits[0],c=visits[1]),
                  observations=len(observed)//8,proof_checks=audited,logs=logs,
                  files={k:digest(v) for k,v in data.items()})
    data["report.json"] = abi.serialize(report,pretty=True)
    publish(a,plan["report"],data)
    print("Checked 372 helper positions (270 deterministic, 102 choice),"
          " 34353 observations, 402 mutations and 41 proof dependencies.",plan["report"])


def carry_rows(mode,*inputs):
    return run_checker("reconciliation/reply_rows",["carry-"+mode],inputs)


def carry_transfer(sail,c,thumb):
    templates = (HERE/"reply_rows/carry_blocks.json").read_bytes()
    expected,actual = json.loads(carry_rows("transfer",serialized([sail,c,thumb]),templates))
    abi.census.correspond(expected.encode(),actual.encode())
    return digest(actual.encode())


def carry_controls(programs,examples):
    results = {}
    def reject(name,fn,*args):
        try:
            fn(*args)
        except ValueError as exc:
            results[name] = str(exc).split(":")[0]
        else:
            raise ValueError("accepted "+name)
    rules = json.loads((HERE/"reply_rows/carry_edits.json").read_bytes())
    edits = helper_reply("mutations",[*programs,rules])
    for (label,side,key,*_),body in zip(rules,edits,strict=True):
        pair = list(programs)
        pair[side] = {**pair[side],key:body}
        reject(label,paired_helpers,"carry",*pair)
    for t,(s,c) in examples.items():
        name = "T32ExpandImm_C" if t else "A32ExpandImm_C"
        reject(name+" order",carry_transfer,s.replace("(imm32, carry)","(carry, imm32)",1),c,t)
        reject(name+" carry",carry_transfer,s,c.replace("zPSTATE.zC","zPSTATE.zN",1),t)
        reject(name+" second",carry_transfer,s,c.replace("zcarry = ztup__1","zcarry = ztup__0",1),t)
    check(len(results)==14,"missing carry controls")
    return results


def carry_proofs(a,plan):
    import terminal_boot as driver
    parent,artifact = pinned(a.writes,WRITE_REPORT)
    check(parent["model"]==abi.dec.MODEL==driver.MODEL and
          parent["operands"]==base.REPORT,"different carry parent")
    rows = [r for r in json.loads(artifact["bindings.json"])
            if any(k.endswith(("a32_carry","t32_carry")) for k in r[6])]
    history = [r for r in open_positions(a.arm,a.root)
               if r[6][0]=="writes" and "32_carry" in str(r[6])]
    sites = json.loads(carry_rows("sites",serialized([rows,history,json.loads(artifact["traces.json"])])))
    tree = a.packet/"inputs/new/arm-v9.4-a"
    texts = {k:read(tree/k,12<<20,h).decode()
             for k,h in abi.source.pin.arm(tree,"new")[0]["inputs"]}
    _,callers = abi.source_syntax(texts)
    model = read(a.arm/"compiler/fixed/arm-v9.4-a/c/armv9.c",512<<20,abi.dec.MODEL)
    spans = abi.census.index(model)
    sail,c,_ = immediate_sources("\n".join(texts.values()),model,spans)
    programs = [{k:group[k] for k in plan["helpers"]} for group in (sail,c)]
    visits,banks = paired_helpers("carry",*programs)
    blocks,examples = {},{}
    for k,_,_,_,thumb in sites:
        pair = callers[k][2],model[spans[k]].decode()
        blocks[k] = carry_transfer(*pair,thumb)
        examples[thumb] = pair
    edits = carry_controls(programs,examples)
    tables = serialized(banks)
    expected = run_checker("reconciliation/operand_trials",["carry"],[tables])
    folder = HERE/"reply_rows"
    source = carry_rows("c",model,driver.reset.abi(model).encode(),(folder/"carry.c.in").read_bytes())
    files = {k:artifact[k+".lean"].decode() for k in
             ("ExecutionOperands","ExecutionWrites","ExecutionWritesRows")}
    for k in ("ExecutionHelpers","ExecutionCarry"):
        files[k] = (HERE/(k+".lean")).read_text()
    files["CarryRows"] = carry_rows("render",serialized([sites,banks]),
                                   (folder/"CarryRows.lean.in").read_bytes()).decode()
    runtime = base.runtime(a.packet)
    if a.archive:
        previous = json.loads(read(a.archive/"report.json",1<<20,plan["report"]))
        program,logs = previous["executable"],previous["logs"]
        raw = read(a.archive/"observed.bin",1<<20)
    else:
        raw,program = driver.run(a.packet,a.object,a.gmp.resolve(),a.clang.resolve(),source,b"")
        with TemporaryDirectory() as tmp:
            logs = base.dispatch_audit.replay(files,Path(tmp)/"proof",a.lean_bin.resolve(),1)
    check(raw==expected and len(raw)==262144,"different native expansion")
    audited = validate(files,logs)
    check(audited==70,"unexpected proof dependency count")
    data = {k+".lean":v.encode() for k,v in files.items()}
    data.update({"positions.json":serialized([r[:3] for r in rows]),"sites.json":serialized(sites),
                 "patterns.json":tables,"observed.bin":raw,"carry.c":source})
    report = dict(positions=len(rows),calls=len(sites),writes=WRITE_REPORT,
                  traces=Counter(str(r[5]) for r in rows),transfers=blocks,
                  model=abi.dec.MODEL,object=driver.OBJECT,runtime=digest(serialized(runtime)),
                  executable=program,pairs=len(raw)//16,controls=edits,swapped=len(rows),
                  statements=dict(sail=visits[0],c=visits[1]),
                  bodies=[{k:digest(v.encode()) for k,v in pair.items()} for pair in programs],
                  audited=audited,logs=logs,files={k:digest(v) for k,v in data.items()})
    data["report.json"] = abi.serialize(report,pretty=True)
    publish(a,plan["report"],data)
    print("Checked 34 tuple components, 16384 native pairs, 48 controls and"
          " 70 proof dependencies.",plan["report"])


def reply_projection(packet,arm,folder):
    parent,data = pinned(folder,WRITE_REPORT)
    check(parent["model"]==abi.dec.MODEL and parent["runtime"]==write_runtime(packet),
          "wrong runtime or repaired C")
    traces,bindings = (json.loads(data[k+".json"]) for k in ("traces","bindings"))
    requests = REPLY_PROGRAMS["requests"]
    records = json.loads(run_checker("reconciliation/reply_rows",["sites"],[
        serialized([traces,bindings,contracts(traces),requests])]))
    source,c,enums = reply_inputs(packet,arm)
    tables = reply_banks(source,c,enums)
    masks = paired_masks(source,c)
    check(masks["cases"]==dict(pair=23360,undefined=1216,assertion=8192),"mask outcomes changed")
    stats = dict(writes=WRITE_REPORT,model=abi.dec.MODEL,runtime=parent["runtime"],
                 groups=Counter(r[4] for r in records),positions=len(records),
                 calls=len({tuple(r[:2]) for r in records}),decoders=len({r[0] for r in records}),
                 controls=reply_controls(source,c),masks=masks,remaining=parent["helper_values"]-len(records),
                 hashes={k+ext:digest(v.encode()) for codes,ext in ((source,".sail"),(c,".c"))
                         for k,v in codes.items()})
    products = dict(positions=[r[:3] for r in records],sites=records,
                    tables=dict(source=tables[0],emitted=tables[1],enums=enums))
    files = {k:data[k+".lean"].decode() for k in ("ExecutionOperands","ExecutionWrites",
                                                  "ExecutionWritesRows")}
    files["ExecutionReplies"] = (HERE/"ExecutionReplies.lean").read_text()
    files["ExecutionRepliesRows"] = run_checker("reconciliation/reply_rows",["render"],[
        serialized([tables,records,len(enums["Constraint"]),requests]),
        (HERE/"reply_rows/ExecutionRepliesRows.lean.in").read_bytes()]).decode()
    return stats,products,files


def reply_proofs(args):
    stats,products,files = reply_projection(args.packet,args.arm,args.writes)
    available = {tuple(r[:3]) for r in open_positions(args.arm,args.root) if r[6][0]=="writes"}
    check(set(map(tuple,products["positions"]))<=available,"wrong operand parent")
    operand_delivery(args,REPLY_REPORT,stats,products,files,
                     "Verified helper replies at 550 guarded arguments.")


def mask_proofs(args,plan):
    _,req = pinned(args.requests,STAGES["requests"]["report"])
    _,paths = pinned(args.paths,PATH_REPORT)
    parent,data = pinned(args.operands/"replies",REPLY_REPORT)
    source,c,_ = reply_inputs(args.packet,args.arm)
    bundle = b"[" + b",".join([req["requests.json"],paths["events.json"],data["sites.json"]]) + b"]"
    folder = HERE/"mask_requests"
    raw = run_checker("reconciliation/mask_requests",[],[
        bundle,c["DecodeBitMasks"].encode(),(folder/"modes.json").read_bytes(),
        (folder/"MaskRows.lean.in").read_bytes()])
    header,lean = raw.split(b"\n",1)
    records,tests,throws,asserts = json.loads(header)
    projected = paired_masks(source,c)
    check(projected == parent["masks"],"paired helper semantics changed")
    files = {}
    for group in (req,paths,{"ExecutionReplies.lean":data["ExecutionReplies.lean"]}):
        for key,body in group.items():
            if key.endswith(".lean"):
                check(files.setdefault(key[:-5],body.decode()) == body.decode(),"changed common module")
    for name in plan["local"]:
        files[name] = (HERE/(name+".lean")).read_text()
    files["MaskRows"] = lean.decode()
    report = dict(requests=STAGES["requests"]["report"],paths=PATH_REPORT,replies=REPLY_REPORT,
                  helper=projected,transfers=len(records),consumers=30,
                  throws=throws,assertions=asserts,mutations=tests)
    print(projected,flush=True)
    seal(args,plan["report"],files,dict(decoders=records),report,plan["imports"],plan["negative"])


def binding_proofs(args,plan):
    import effect_graph
    _,values = pinned(args.values,effect_graph.VALUE_REPORT)
    _,formals = pinned(args.arm/"compiler/execution-formals",abi.REPORT)
    targets = json.loads(values["targets.json"])
    sigs = json.loads(formals["signatures.json"])
    rows = [[k,sigs[k]["parameters"],code] for k,code in sorted(targets.items())]
    raw = run_checker("reconciliation/effect_programs",["bindings"],
                      [serialized(rows),(HERE/"effect_programs/Bindings.lean.in").read_bytes()])
    header,source = raw.decode().split("\n",1)
    patterns,names,total,swaps = json.loads(header)
    report = dict(values=effect_graph.VALUE_REPORT,signatures=abi.REPORT,targets=len(names),uses=total,
                  swaps=swaps,patterns=len(patterns))
    print(report,flush=True)
    seal(args,plan["report"],dict(EffectBindings=source),dict(patterns=patterns,targets=names),
         report,plan["imports"],plan["negative"])


def operand_documents(packet, model, lean, archive):
    """Authenticate the original inputs and replay the two ordered argument modules."""
    report, tables = base.read_arguments(base.inputs(packet, model))
    false, modules = base.replay("false")
    report.update(model=abi.dec.MODEL, signatures=abi.REPORT, dispatch=abi.dec.REPORT,
                  false_claims=false, runtime=base.runtime(packet))
    source = run_checker(base.ATOMS, ["rows"], [serialized(tables["positions"]["rows"])],
                         trailing=[HERE/"operand_atoms/ExecutionRows.lean.in"])
    files = {"ExecutionOperands": (HERE/"ExecutionOperands.lean").read_text(),
             "ExecutionRows": source.decode()}
    if archive:
        logs = json.loads(read(archive/"report.json", 1 << 20, base.REPORT))["logs"]
    else:
        check(lean, "supply --lean-bin for fresh proof replay")
        with TemporaryDirectory() as stage:
            root = Path(stage).resolve()/"proof"
            logs = base.dispatch_audit.replay(files, root, lean.resolve(), 1)
            responses = []
            for body in modules:
                (root/"False.lean").write_text(body)
                result = subprocess.run([lean.resolve()/"lean", "-j1", "False.lean"], cwd=root,
                                        env=dict(os.environ, LEAN_PATH=str(root), LEAN_NUM_THREADS="1"),
                                        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
                responses.append([result.returncode, result.stdout])
            base.replay("diagnostics", responses)
    base.replay("verify", files, logs)
    data = {k+".json": serialized(v) for k, v in tables.items()}
    data.update({name+".lean": text.encode() for name, text in files.items()})
    report.update(logs=logs, files={k: digest(v) for k, v in data.items()})
    data["report.json"] = abi.serialize(report, pretty=True)
    return data


def main():
    p = argparse.ArgumentParser(description=__doc__,allow_abbrev=False)
    stage = p.add_mutually_exclusive_group(required=True)
    stage.add_argument("--interaction",dest="stage",action="store_const",const="interaction")
    for key in STAGES:
        stage.add_argument("--run-"+key,dest="stage",action="store_const",const=key)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--out",type=Path)
    mode.add_argument("--archive",type=Path)
    p.add_argument("--lean-bin",type=Path)
    fields = sorted({k for plan in STAGES.values() for k in plan["inputs"]})
    for field in fields:
        p.add_argument("--"+field,type=Path)
    for field in ("object","gmp","clang"):
        p.add_argument("--"+field,type=Path)
    p.add_argument("--jobs",type=int,choices=range(1,5))
    args = p.parse_args()
    plan = (json.loads((AUDIT/"interaction.json").read_bytes()) if args.stage == "interaction"
            else STAGES[args.stage])
    if {k for k in fields if getattr(args,k) is not None} != set(plan.get("inputs",())):
        p.error("expected paths for "+args.stage+" "+", ".join(plan.get("inputs",())))
    if not plan.get("label") and args.jobs is not None and args.stage != "bindings":
        p.error("this stage runs serially")
    native_stages = ("effects","enable","system","condition","carry","helpers")
    if args.stage not in ("trials",*native_stages) and any((args.object,args.gmp,args.clang)):
        p.error("object, GMP and compiler paths apply only to native trial replay")
    if args.stage == "formals":
        if args.lean_bin:
            p.error("the signature audit does not use Lean")
        data = abi.documents(args.packet, args.model)
        publish(args, abi.REPORT, data, exact=False)
        print("Checked 2,573 execution definitions and 11,235 direct calls."
              " The ABI check leaves anonymous argument provenance open.", abi.REPORT)
    elif args.stage == "operands":
        data = operand_documents(args.packet, args.model, args.lean_bin, args.archive)
        publish(args, base.REPORT, data, exact=False)
        print("Checked 11,235 calls and all 2,976 anonymous operands."
              " Rejected 896 equal-type permutations.", base.REPORT)
    elif args.stage in native_stages:
        if args.out and not (args.object and args.gmp and args.lean_bin):
            p.error("fresh replay requires --object, --gmp and --lean-bin")
        args.clang = args.clang or Path("/usr/bin/clang")
        if args.stage=="helpers":
            helper_proofs(args,plan)
        elif args.stage=="carry":
            carry_proofs(args,plan)
        elif args.stage=="condition":
            condition_proofs(args,plan)
        elif args.stage=="effects":
            count_proofs(args,plan)
        elif args.stage=="system":
            system_proofs(args,plan)
        else:
            enable_proofs(args,plan)
    elif args.stage == "dimensions":
        dimension_proofs(args)
    elif args.stage == "writes":
        write_proofs(args,plan)
    elif args.stage == "trials":
        if args.out and not (args.object and args.gmp):
            p.error("fresh trials require --object and --gmp")
        scalar_trials(args,plan)
    elif args.stage == "interaction":
        files = {name:(HERE/(name+".lean")).read_text() for name in plan["files"]}
        seal(args,plan["report"],files,{},{"interface":plan["interface"]},plan["imports"],plan["negative"])
    elif args.stage in ("plain","guarded","builtin","availability"):
        availability(args,plan)
    elif args.stage == "lengths":
        length_proofs(args)
    elif args.stage == "returns":
        decoder_returns(args,plan)
    elif args.stage == "flow":
        decoder_flow(args,plan)
    elif args.stage == "primitive":
        modules,data,report = primitive_projection(args)
        seal(args,plan["report"],modules,data,report,plan["imports"],plan["negative"])
        print("Verified 12 low scans and 24 IT operands under T16 fetch provenance.")
    elif args.stage == "paths":
        path_proofs(args,plan)
    elif args.stage == "observe":
        modules,data,report = observation_projection(args)
        print(report["indices"],"feature indices,",report["other_helpers"],flush=True)
        seal(args,plan["report"],modules,data,report,plan["imports"],plan["negative"])
    elif args.stage == "requests":
        request_proofs(args,plan)
    elif args.stage == "expand":
        expansion_proofs(args,plan)
    elif args.stage == "masks":
        mask_proofs(args,plan)
    elif args.stage == "join":
        files,tables,summary = decoder_join(args.packet,args.arm,args.root,args.operands,args.lengths)
        seal(args,JOIN_REPORT,files,tables,summary,plan["imports"],plan["negative"])
        print("Joined 3,909 decoders to 11,235 execution sites.")
    elif args.stage == "scalar":
        scalar_proofs(args,plan)
    elif args.stage == "replies":
        reply_proofs(args)
    elif args.stage == "arithmetic":
        arithmetic_proofs(args,plan)
    elif args.stage == "closure":
        closure_proofs(args,plan)
    elif args.stage == "entry":
        entry_proofs(args,plan)
    elif args.stage == "sites":
        files,tables,summary = ordered_sites(args)
        seal(args,SITE_REPORT,files,tables,summary,plan["imports"],plan["negative"])
        print("Checked 11,235 ordered call sites, 1,078 outer conditions and 24 IT read positions.")
    elif args.stage == "bindings":
        binding_proofs(args,plan)
    elif args.stage == "arguments":
        argument_proofs(args,plan)
    elif args.stage == "policy":
        policy_proofs(args,plan)
    elif args.stage == "selected":
        selected(args,plan)
    elif args.stage in ("extension","selectors"):
        supplement(args,plan)
    elif args.stage == "chain":
        summary = dict(parents=plan["parents"],decoders=3909,targets=64,calls=176,
                       mutations=["gate","ordinal","length","feature","pending"])
        seal(args,plan["report"],sources(args.stage,args),{},summary,plan["imports"],plan["negative"])
    elif args.stage == "realized":
        summary = dict(parents=plan["parents"],decoders=3909,helpers=88,arguments=196)
        seal(args,plan["report"],sources(args.stage,args),{},summary,plan["imports"],plan["negative"])
    else:
        files = invocation(args,plan) if args.stage=="invocation" else sources(args.stage,args)
        summary = dict(parents=plan["parents"],sites=SITE_REPORT,decoders=3909,
                       calls=11235,positions=74449)
        seal(args,plan["report"],files,{},summary,plan["imports"],plan["negative"],
             jobs=args.jobs or 3,label=plan["label"])


if __name__ == "__main__":
    main()
