"""Rebind unresolved operand trees to the exact decoder, opcode slices and ABI."""
from collections import Counter, defaultdict
import json
import re

import execution_dimensions as dims
import execution_provenance as producer

abi, check, read = dims.abi, dims.check, dims.read


class Target(producer.Target):
    def read(self,raw,line,path):
        if "zimm8" in self.widths and raw == "UINT64_C(0b000000)":
            return ("bits_zero",6)
        return super().read(raw,line,path)

    def bits(self,term):
        if term[0] == "repeat":
            check(term[2] == ("lit","2"), "unexpected fixed replication")
            return 2*self.bits(term[1])
        return super().bits(term)


def inputs(packet,arm,root,inspection=None):
    rows = defaultdict(list)
    for row in dims.open_positions(arm,root):
        if row[8] == "scalar":
            rows[row[0]].append(row[1:8])
    check(sum(map(len,rows.values())) == 2666 and len(rows) == 1261,"operand domain")
    _,calls = dims.pinned(arm/"compiler/execution-formals",abi.REPORT)
    sites,signatures = [json.loads(calls[f+".json"]) for f in ("sites","signatures")]
    _,forms = dims.pinned(arm/"compiler/formals",abi.dec.REPORT)
    slices = json.loads(forms["bindings.json"])
    tree = packet/"inputs/new/arm-v9.4-a"
    files = {k:read(tree/k,12<<20,h).decode()
             for k,h in abi.source.pin.arm(tree,"new")[0]["inputs"]}
    _,bodies = abi.source_syntax(files)
    dec = abi.dec.read_source({k:files[k] for k in abi.source.INSTRUCTIONS})
    model = read(arm/"compiler/fixed/arm-v9.4-a/c/armv9.c",512<<20,abi.dec.MODEL)
    spans = abi.census.index(model)
    if inspection is not None:
        inspection("\n".join(files.values()),model,spans)
    for k,refs in rows.items():
        target,actuals,body = bodies[k]
        expected = sites[k]
        check(target == expected["target"] and actuals ==
              [xs for xs,_,_ in expected["calls"]]+expected["pruned"],"changed call")
        code = model[spans[k]].decode()
        shape = dec[k]
        check(abi.dec.shape(shape.args) == shape.pattern and
              slices[k]["slices"] == list(map(list,shape.slices)), "different decoder field binding")
        fields = dict(zip(shape.args,shape.slices,strict=True))
        widths = {abi.encode(name):w for name,(_,w) in fields.items()}
        params,_ = abi.head(code,k)
        check(params == ", ".join("uint64_t "+y for y in widths),"field order")
        sail = producer.Sail(body)
        c = Target(code,widths|sail.widths)
        args = signatures[target]["parameters"]
        for i,j,x,y,kind,a,b in refs:
            check(abi.CALL.findall(code)[i][2].split(", ")[j] == y, "wrong emitted slot")
            left,right = (producer.trace if kind == "anonymous" else producer.named_tree)(
                sail,c,x,y,i)
            check(json.loads(json.dumps((left,right))) == [a,b],"altered producer")
        yield k,refs,fields,sail,c,args


def bindings(sail,c,fields,refs,definitions=None):
    """Expand each local, including expressions inlined into the caller.
    Identifiers in the C history must resolve to the actual declaration.
    Do not conflate width, spelling and the value of an enum constructor.
    """
    if "let imm8 : bits(8) =" in sail.text:
        check("imm8" not in fields and c.declared["zimm8"][0][1] == "uint64_t","local byte")
        c.widths["zimm8"] = 8
    seen = {}
    def walk(x,a,b,limit):
        if a[0] == "id":
            name = a[1]
            alias = abi.encode(name)
            bound = b == ("id",alias)
            if name in fields or name in CONSTANTS:
                check(bound, "wrong leaf "+name)
                return
            check(name not in x,"recursive local")
            body = sail.expression(name)
            if definitions is not None:
                check(definitions.setdefault(name,body) == body,"different scalar definition")
            if bound:
                candidate = c.tree(alias,limit)
                at = c.rows[alias][0].line
            else:
                candidate,at = b,limit
            if body[0] == "writes":
                if not bound:
                    check(name == "scale","unidentified inline assignment")
                    alias, = [k for k,rs in c.rows.items() if len(rs)==3 and
                              rs[0].operands=="zinit_scale"]
                    check(c.tree(alias,limit) == b, "scale scratch")
                record = (alias,body,candidate)
                check(record == seen.setdefault(name,record),"different use of local")
            walk(x+(name,),body,candidate,at)
        elif a[0] == "undefined_enum":
            check(a == b, "enum initializer")
        else:
            check(len(a) == len(b) and a[0] == b[0],"operation mismatch "+repr((a,b)))
            for p,q in zip(a[1:],b[1:],strict=True):
                if isinstance(p,tuple):
                    walk(x,p,q,limit)
                else:
                    check(p == q,"different scalar")
    for i,j,x,y,kind,a,b in refs:
        left,right = (producer.trace if kind == "anonymous" else producer.named_tree)(sail,c,x,y,i)
        walk((x,),left,right,c.calls[i])
    return seen


def guarded(packet,arm,root):
    result = []
    for k,refs,fields,sail,c,args in inputs(packet,arm,root):
        choices = bindings(sail,c,fields,refs)
        for name,(slot,*_) in choices.items():
            result.append((k,name,slot))
    return sorted(result)


CONSTANTS = {"MemOp_LOAD":("mem",0), "MemOp_STORE":("mem",1), "MemOp_PREFETCH":("mem",2),
             "lst_64b":("lit","0b10"), "lst_64bv":("lit","0b01"), "lst_64bv0":("lit","0b11"),
             "LOG2_TAG_GRANULE":("lit","4")}
