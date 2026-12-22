#!/usr/bin/env python3
"""Fill every ordered Arm argument position using the qualified operand families."""
from collections import Counter
import json
from pathlib import Path

import execution_helpers
import execution_scalar
import execution_writes
import open_operands as inventory
import operand_proofs as proof
import operand_rows as generated

abi,base,dims,check = inventory.abi,inventory.base,inventory.dims,inventory.check
REPORT = "1a66ac03f547e43124b12ead92957cfb3677823415f597bc4832cfd0ceecdd17"
PINS = {"scalar":execution_scalar.REPORT,"writes":execution_writes.REPORT,
        "helpers":execution_helpers.REPORT}

NEGATIVE = ["ordinary .other = true",
            "ReadSite.fits ⟨\"wback\",1,ExecutionWrites.t0,by decide⟩ \"wback\" 0 = true",
            "ExecutionOperands.getSigned (-(2^63)-1) = some (-(2^63)-1)",
            "ExecutionOperands.noOther [.unit,.other,.unit] = true"]


def inputs(a):
    files,parts = {},{}
    for key,path,pin in [("parent",a.root/"execution-operands",base.REPORT),
                         ("dimensions",a.root/"execution-dimensions",dims.REPORT),
                         *((k,getattr(a,k),v) for k,v in PINS.items())]:
        info,data = dims.pinned(path,pin)
        check(info["model"] == abi.dec.MODEL and info["signatures"] == abi.REPORT,
              "wrong compiler model")
        for name,source in data.items():
            if name.endswith(".lean") and name != "DimensionRows.lean":
                m = name[:-5]
                check(files.setdefault(m,source.decode()) == source.decode(),"conflicting proof files")
        parts[key] = {k[:-5]:json.loads(v) for k,v in data.items()
                      if k.endswith(".json") and k not in ("named.json","anonymous.json")}
    _,raw = dims.pinned(a.arm/"compiler/execution-formals",abi.REPORT)
    sites = json.loads(raw["sites.json"])
    for k in ("OperandClosure","OperandPlan"):
        files[k] = (proof.HERE/(k+".lean")).read_text()
    return files,parts,sites


def positions(parts,rows):
    for k in PINS:
        expected = [list(t[:3]) for t in rows if inventory.family(t[6][0]) == k]
        got = parts[k]["positions"]
        check(len(got) == len(expected) and sorted(got) == sorted(expected),"wrong "+k+" coverage")
    scalar,write,helper = [parts[k] for k in ("scalar","writes","helpers")]
    check(helper["positions"] == [list(r[:3]) for r in rows if r[6][0] in inventory.HELPER],
          "helper order")
    for data,records in [(scalar,scalar["instances"]),(write,write["bindings"])]:
        check(data["positions"] == [r[:3] for r in records],"position order")
    chosen = {tuple(p) for p in helper["choices"]}
    check(chosen == {r[:3] for r in rows if r[6][0] in execution_helpers.CHOICE} and
          not chosen.intersection(map(tuple,helper["deterministic"])) and
          sorted(helper["deterministic"]+helper["choices"]) == sorted(helper["positions"]),
          "choice accounting")
    loc,names,early = generated.validate_reads(scalar,write)
    unique,rules = {},{}
    for pos,rule in zip(helper["positions"],helper["rules"],strict=True):
        rules[tuple(pos)] = "h"+str(unique.setdefault(rule,len(unique)))
    for k,i,j,idx,*_ in scalar["instances"]:
        rules[k,i,j] = "s"+str(idx)
    for k,i,j,x,y,idx,*_ in write["bindings"]:
        rules[k,i,j] = "w"+str(idx)
    check(len(rules) == 5848 and len(unique) == 26,"wrong rules")
    return rules,loc,names,early


def controls(parts,rows):
    edits = []
    def mutation(name,data,key,index,new):
        old = data[key][index]
        check(old != new,"inactive control "+name)
        data[key][index] = new
        try:
            positions(parts,rows)
        except (ValueError,KeyError):
            edits.append(name)
        else:
            raise ValueError("accepted "+name)
        finally:
            data[key][index] = old
    for k in PINS:
        z = parts[k]
        first,second = z["positions"][:2]
        mutation(k+" duplicate",z,"positions",0,second)
        z["positions"][0],z["positions"][1] = second,first
        try:
            positions(parts,rows)
        except ValueError:
            edits.append(k+" swap")
        else:
            raise ValueError("accepted reordered "+k)
        finally:
            z["positions"][0],z["positions"][1] = first,second
    z = parts["writes"]
    i,r = next((i,r) for i,r in enumerate(z["prefixes"]) if r[3] < r[4])
    mutation("late read",z,"prefixes",i,r[:3]+[r[4]]+r[4:])
    mutation("skipped use",z,"prefixes",i,r[:-1]+[r[-1][1:]])
    mutation("unrestricted choice",parts["helpers"],"choices",0,parts["helpers"]["deterministic"][0])
    return edits


def inventory_table(a):
    files,parts,sites = inputs(a)
    rows = inventory.read_open(a.arm,a.root)
    rules,local,names,early = positions(parts,rows)
    edits = controls(parts,rows)
    parent = parts["parent"]["positions"]
    primary = generated.primary(files,parent)
    dims_by_key = parts["dimensions"]["dimensions"]
    dimension = {}
    for k,r in dims_by_key.items():
        for i,(n,v) in enumerate(r["arms"]):
            key = r["size"],n,v
            check((k,i,1) not in rules,"duplicate dimension")
            rules[k,i,1] = "d"+str(dimension.setdefault(key,len(dimension)))
    counts,types = Counter(),Counter()
    calls,programs = {},{}
    targets,formerly_open = set(),set()
    for k,order in parent["calls"].items():
        env = tuple(local.get(k,{}).values())
        ids = calls[k] = []
        target = sites[k]["target"]
        targets.add(target)
        for i,base_idx in enumerate(order):
            record = tuple(term or rules.pop((k,i,j)) for j,term in enumerate(primary[base_idx]))
            kinds = [s[0] for s in record]
            counts.update(kinds)
            mask = "".join(sorted(set(kinds)-set("b")))
            types[mask or "base"] += 1
            if mask and mask != "d":
                formerly_open.add(target)
            ids.append(programs.setdefault((env,record),len(programs)))
    check(not rules and len(targets) == 2573 and len(formerly_open) == 711 and
          len(calls) == 3909 and sum(types.values()) == 11235 and
          counts == dict(b=68406,s=2666,w=2810,h=372,d=195),"incomplete ordered call set")
    files["OperandCorpus"] = generated.render(files,list(dimension),list(programs),names)
    data = dict(calls=calls,programs=list(programs),dimensions=list(dimension),
                locations=list(names),early=early)
    info = dict(model=abi.dec.MODEL,operands=base.REPORT,signatures=abi.REPORT,
                dimensions=dims.REPORT,parents=PINS,decoders=len(calls),targets=len(targets),
                affected_targets=len(formerly_open),positions=sum(counts.values()),families=counts,
                calls=sum(types.values()),combinations=types,programs=len(programs),
                selectors=len(names),early=len(early),edits=edits)
    return files,data,info


def main():
    p = proof.parser(__doc__)
    for k in PINS:
        p.add_argument("--"+k,type=Path,required=True)
    args = p.parse_args()
    files,tables,report = inventory_table(args)
    print("Composed",report["programs"],"ordered programs for",report["calls"],"calls",flush=True)
    proof.seal(args,REPORT,files,tables,report,
               "import OperandCorpus\nopen NiuePay NiuePay.OperandPlan",NEGATIVE)
    print("Checked",report["positions"],"positions across",report["targets"],"targets.")


if __name__ == "__main__":
    main()
