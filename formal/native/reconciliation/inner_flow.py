"""Compare lexical event paths with independent symbolic execution of the repaired C graph."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re

import inner_paths as early
import execution_dimensions as dims
import execution_writes_paths as paths
import operand_proofs as proof
from execution_dimensions import check


class BDD:
    """Per-decoder reduced ordered decision diagram. Terminals have ids 0 and 1."""
    def __init__(self):
        self.nodes = [(1<<32,0,0),(1<<32,1,1)]
        self.ids = {}
        self.neg = {0:1,1:0}
        self.memo = {}

    def fork(self,point,lo,hi):
        if lo==hi:
            return lo
        key = point,lo,hi
        if key not in self.ids:
            self.ids[key] = len(self.nodes)
            self.nodes.append(key)
        return self.ids[key]

    def inv(self,k):
        if k not in self.neg:
            point,lo,hi = self.nodes[k]
            u = self.fork(point,self.inv(lo),self.inv(hi))
            self.neg[k],self.neg[u] = u,k
        return self.neg[k]

    def meet(self,a,b):
        if a>b:
            a,b = b,a
        if a==0:
            return 0
        if a==1 or a==b:
            return b
        if (a,b) not in self.memo:
            i,x,y = self.nodes[a]
            j,v,w = self.nodes[b]
            if i<j:
                v = w = b
            if j<i:
                x = y = a
            self.memo[a,b] = self.fork(min(i,j),self.meet(x,v),self.meet(y,w))
        return self.memo[a,b]

    def join(self,a,b):
        return self.inv(self.meet(self.inv(a),self.inv(b)))

    def cube(self,tests):
        out = 1
        for _,i,b in reversed(tests):
            out = self.meet(out,self.fork(i,int(not b),int(b)))
        return out


def blocks(lines):
    jumps = {}
    labels = {}
    stack = []
    end = {}
    for n,l in enumerate(lines):
        if l.endswith("{"):
            stack.append(n)
        elif l=="}":
            end[stack.pop()] = n
        elif l.endswith(": ;"):
            check(l[:-3] not in labels,"label alias")
            labels[l[:-3]] = n
    check(not stack,"missing brace")
    for i,n in end.items():
        if lines[i].startswith("if ("):
            if lines[n+1]=="else {":
                jumps[i] = n+2
                jumps[n] = end[n+1]+1
            else:
                jumps[i] = n+1
    return labels,jumps


def graph(flow,events):
    """Reachability for all branch assignments, even inconsistent data valuations.

    Continue through assertions only in the normal case. Allow both outcomes
    of every actual pending test. Direct throws route through the physical
    goto before the next event. Calls can never reach another event.
    """
    lines = flow.lines
    labels,jumps = blocks(lines)
    b = BDD()
    reach = [0]*(len(lines)+1)
    reach[0] = 1
    active,pending,called,ret,exceptional = 1,0,0,0,0
    sites = {m:(kind,a) for (kind,_),a,m in events}
    stats = Counter()
    proof_rows = []
    for n,l in enumerate(lines):
        r = reach[n]
        def send(dest,cube):
            check(n<dest<=len(lines),"backward edge")
            check(not b.meet(reach[dest],cube),"repeated transition")
            reach[dest] = b.join(reach[dest],cube)

        if n in sites:
            kind,a = sites[n]
            lexical = b.cube(a)
            check(r==b.meet(active,lexical),"other event path "+str((n,kind)))
            check(not b.meet(called,r),"post-execution effect")
            if kind in early.exits.KINDS:
                pending = b.join(pending,r)
                active = b.meet(active,b.inv(r))
            if kind=="call":
                called = b.join(called,r)
            stats["effects"] += 1
            proof_rows.append([n,kind,r,lexical,active])
        if l.startswith("return "):
            stats["returns"] += 1
            if l=="return UNIT;":
                check(not b.meet(exceptional,r),"double exception")
                exceptional = b.join(exceptional,r)
            else:
                check(re.fullmatch(r"return z\w+;",l) and not b.meet(ret,r),"other return")
                ret = b.join(ret,r)
            continue
        if l.startswith("sail_match_failure("):
            check(r==0,"reachable match failure")
            stats["unreachable"] += 1
            continue
        if l.startswith("if (") or l.startswith("@unless "):
            yes = b.meet(r,b.fork(n,0,1))
            no = b.meet(r,b.fork(n,1,0))
            if l=="if (have_exception) {":
                stats["checks"] += 1
                pending = b.join(pending,yes)
                active = b.meet(active,b.inv(yes))
            if n in jumps:
                send(n+1,yes)
                send(jumps[n],no)
            else:
                check(l.startswith("@unless "),"conditional without transfer")
                send(n+1,yes)
                send(labels[l.split()[-1]],no)
            stats["branches"] += 1
        elif l.startswith("goto "):
            stats["gotos"] += 1
            send(labels[l[5:-1]],r)
        elif n in jumps:
            check(l=="}","unexpected block exit")
            send(jumps[n],r)
        else:
            send(n+1,r)
    check(not reach[-1] and ret==active and exceptional==pending and
          pending==b.inv(active),"unaccounted return")
    stats.update(nodes=len(b.nodes),statements=len(lines))
    return stats,proof_rows,sha256(proof.serialized(b.nodes)).hexdigest()


REPORT = "9e068028d3b2771a8767e9cd77cda9d87a2d00897a459958e78b58ff28302888"
NEGATIVE = ["(true && false) = true","(!true) = true","(false || false) = true"]


def edits(code):
    import copy
    flow = paths.Flow(code,{})
    events = paths.observed_c(flow)
    graph(flow,events)
    controls = []
    lines = flow.lines
    first = next(i for i,x in enumerate(lines) if x.startswith("sail_match_failure("))
    case = lines[first-1][:-3]
    for what,at,line in [
        ("fall through",first-3,";"),
        ("wrong jump",first-3,"goto "+case+";"),
        ("lost exception",next(i for i,l in enumerate(lines)
                              if l.startswith("goto end_block_exception_")),";"),
        ("lost check",lines.index("if (have_exception) {"),"if (zother) {"),
        ("other failure",lines.index("return UNIT;"),"return zret;")]:
        other = copy.deepcopy(flow)
        other.lines[at] = line
        try:
            graph(other,events)
        except ValueError:
            controls.append(what)
        else:
            raise ValueError("accepted "+what)
    (e,g,n),*rest = events
    try:
        graph(flow,[(e,tuple((u,m,not b) for u,m,b in g),n)]+rest)
    except ValueError:
        controls.append("opposite lexical paths")
    check(len(controls)==6,"incomplete graph controls")
    return controls


def run(args):
    rs,_,_,_,_ = paths.decoder_corpus(args,source=False)
    _,data = dims.pinned(args.paths,early.REPORT)
    order = json.loads(data["events.json"])
    check(list(order)==list(rs),"decoder order")
    result,total = {},Counter()
    for k,decoder in rs.items():
        flow = paths.Flow(decoder.target,{})
        events = paths.observed_c(flow,decoder.generated)
        stats,rows,digest = graph(flow,events)
        check(stats["returns"]==2 and stats["unreachable"]==decoder.code.count("sail_match_failure("),
              "other control flow")
        _,copies,early_events,arms,_ = order[k]
        sites = {i:ty for i,ty,*_ in rows}
        check(copies==sum(kind=="call" for kind in sites.values()),"other calls")
        for _,m,_,action in early_events:
            name = action[0]
            expected = {"error":action[1],"failed":"Unreachable",
                        "compatible":"SetBTypeCompatible","require":"assert","helper":action[1]}[name]
            if expected=="ExceptionTaken":
                expected = "EndOfInstruction"
            check(sites.pop(m)==expected,"other early exit")
        check(set(sites.values())<={"call","assert"} and
              sum(x=="assert" for x in sites.values())>=len(arms),"unmatched steps")
        total.update(stats)
        result[k] = [stats,rows,digest]
    check(total["effects"]==18716 and total["unreachable"]==20180 and
          total["checks"]==11338,"flow coverage")
    return result,dict(paths=early.REPORT,totals=total,controls=edits(rs["zdecode_ABS_Z_P_Z__"].code))


def main():
    p = proof.parser(__doc__)
    for k in ("operands","paths"):
        p.add_argument("--"+k,type=Path,required=True)
    args = p.parse_args()
    results,report = run(args)
    print(report["totals"],flush=True)
    proof.seal(args,REPORT,{"InnerFlow":(proof.HERE/"InnerFlow.lean").read_text()},
               dict(flow=results),report,"import InnerFlow",NEGATIVE)


if __name__=="__main__":
    main()

