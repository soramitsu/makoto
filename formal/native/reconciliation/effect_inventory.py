"""Cross-check the ordered call populations of the different projections."""
from collections import Counter,defaultdict
import csv
import io
import json

import effect_a32
import effect_graph
import effect_mops
import effect_predicate
import effect_remaining
import effect_search
import effect_values
import effect_vector
import inner_effects
import inner_join
from open_operands import abi,check,dims


def inventory(root,inner,arm):
    _,src = dims.pinned(arm/"compiler/execution-formals",abi.REPORT)
    sigs,declared = (json.loads(src[k+".json"]) for k in ("signatures","sites"))
    _,joined = dims.pinned(inner/"join",inner_join.REPORT)
    labels = json.loads(joined["labels.json"])
    sites = json.loads(joined["sites.json"])
    _,graph = dims.pinned(root/"graph",effect_graph.REPORT)
    ids = json.loads(graph["targets.json"])
    rows = json.loads(graph["graphs.json"])
    _,values = dims.pinned(root/"values",effect_values.REPORT)
    selected = set(json.loads(values["targets.json"]))
    check(set(sigs)==ids.keys() and len(sigs)==2573,"graph labels")
    check(json.loads(values["indices.json"])==[j for j,x in enumerate(labels) if x[2] in selected],
          "program labels")

    family = {}
    for name,packet,mod in [
        ("count", inner/"effects",inner_effects), ("vector",root/"vector",effect_vector),
        ("predicate",root/"predicate",effect_predicate), ("a32",root/"a32",effect_a32),
        ("remaining",root/"remaining",effect_remaining), ("search",root/"search",effect_search),
        ("mops trials",root/"mops",effect_mops)]:
        _,data = dims.pinned(packet,mod.REPORT)
        symbols = json.loads(data["targets.json"])
        check(len(set(symbols))==len(symbols) and not family.keys() & set(symbols) and
              set(symbols)<=sigs.keys(),"overlap "+name)
        for k in symbols:
            family[k] = name
        if name=="mops trials":
            positions = json.loads(data["sites.json"])
        elif name=="search":
            positions = json.loads(data["labels.json"])
        else:
            positions = [[v[0],v[1:4]] for v in json.loads(data["calls.json"])]
        check(sorted(positions)==[[j,x] for j,x in enumerate(labels) if x[2] in symbols],
              "site inventory "+name)
    check(selected=={k for k in sigs if family.get(k)!="count"},"effect complement")

    counts,decoders = defaultdict(Counter),defaultdict(set)
    for (d,i,k),(gate,_) in zip(labels,sites,strict=True):
        check(declared[d]["target"]==k,"site target")
        s,c,_ = declared[d]["calls"][i]
        counts[k].update(calls=1,sail=len(s),c=len(c),gated=gate)
        decoders[k].add(d)
    stream = io.StringIO()
    writer = csv.writer(stream,lineterminator="\n")
    writer.writerow(["family_packet","sail_source","sail_function","generated_c_function",
                     "inner_decoders","call_sites","sail_arguments","c_positions","gated_sites",
                     "graph_index","graph_nodes","graph_actions","graph_branches"])
    totals = defaultdict(Counter)
    for k in sorted(sigs,key=lambda k:(k in family,-counts[k]["calls"],sigs[k]["file"],k)):
        name = family.get(k,"projection only")
        stats = counts[k]
        graph_id = ids[k]
        prog = rows[graph_id][0]
        acts = sum(e[0] not in ("?","return","fault") for e in prog)
        tests = sum(e[0]=="?" for e in prog)
        totals[name].update(dict(stats,targets=1))
        writer.writerow([name,sigs[k]["file"],sigs[k]["name"],k,len(decoders[k]),stats["calls"],
                         stats["sail"],stats["c"],stats["gated"],graph_id,len(prog),acts,tests])
    total = sum(totals.values(),Counter())
    check((total["calls"],total["sail"],total["c"])==(11235,74418,74449),"argument coverage")
    for key,stat in sorted(totals.items()):
        print(key,stat["targets"],"targets",stat["calls"],"calls",stat["c"],"positions")
    return stream.getvalue().encode()
