"""Generate closed operand programs from the individual proof inventories."""
from collections import Counter
import json
import re

from open_operands import check
import scalar_terms


def freeze(x):
    return tuple(map(freeze,x)) if isinstance(x,list) else x


def validate_reads(scalar,write):
    limits = {(k,x,y):n for k,x,y,n in scalar["locals"]}
    expected = Counter()
    ranges = {}
    for k,i,j,idx,*_ in scalar["instances"]:
        expr = freeze(scalar["forms"][idx][0])
        for node in scalar_terms.walk(expr):
            if node[0] != "pick":
                continue
            key = k,node[1]
            count = len(node)-2
            check(ranges.setdefault(key,count) == count,"inconsistent selector")
            expected[k,i,j,node[1]] += 1
    observed = Counter()
    reads = {}
    early = []
    for k,x,y,n,total,line,uses in write["prefixes"]:
        key = k,x,y
        check(key not in reads and total == limits[key] == ranges[k,x] and 0 < n <= total,
              "selector at wrong width")
        if n < total:
            check(x == "wback" and (n,total) == (1,2) and
                  all(path == ["tagchecked"] for _,_,_,path in uses),"unknown early read")
            early.append(key)
        check(line >= 0 and uses,"inactive read")
        reads[key] = n
        for i,j,source,path in uses:
            check(source >= 0 and path, "source use")
            observed[k,i,j,x] += 1
    check(observed == expected and len(reads) == len(ranges) == len(limits) == 576 and
          len(early) == 68 and sum(expected.values()) == 1154,"read correspondence")
    local = {}
    names = {}
    for k,x,y,trace,n,contracts in write["locals"]:
        key = k,x,y
        check(reads.pop(key) == n and contracts in ([],["ConditionPassed"]),"stale prefix")
        d = local.setdefault(k,{})
        check(x not in d,"ambiguous local")
        spec = (x,limits[key]-1,trace)
        d[x] = names.setdefault(spec,"p"+str(len(names)))
    check(not reads,"missing local")
    return local,names,early


PRELUDE = """import ExecutionRows
import HelperRows
import ScalarCorpus
import ExecutionWritesRows
import OperandPlan

namespace NiuePay.OperandCorpus
open ExecutionOperands.Fixed OperandPlan OperandClosure
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
noncomputable section

abbrev Program := List ReadSite × List Formula
"""

PROOF = """
def fixed (x : Context) : Context :=
  { x with tables := ExecutionHelpers.fromSail }

theorem paired (x : Context) : (fixed x).tables = ExecutionHelpers.fromC :=
  ExecutionHelpers.paired.symm

theorem closed (p : Program) (_mem : p ∈ programs) (x : Context)
    (ok : usable (fixed x) p.1)
    (atCall : ∀ f ∈ p.2, ready (install (fixed x) p.1 ok) f) :
    ∃ vs, vs.length = p.2.length ∧ ∀ c,
      call c (entries (install (fixed x) p.1 ok) p.2 atCall) = some vs :=
  complete_row _ _ _ _ _

#print axioms size
#print axioms paired
#print axioms closed
end
end NiuePay.OperandCorpus
"""


def render(files,tables,rows,locations):
    lines = [PRELUDE]
    for (x,last,trace),label in locations.items():
        lines.append(f'def {label} : ReadSite := ⟨"{x}",{last},ExecutionWrites.t{trace},by decide⟩')
    keys = {}
    def atom(name):
        if name in keys:
            return keys[name]
        k,i = name[0],name[1:]
        if k == "b":
            rhs = f".base a{i} (by rfl)"
        elif k == "h":
            rhs = ".helper ExecutionHelpers.rule"+i
        elif k == "w":
            rhs = ".writes ExecutionWrites.t"+i
        elif k == "s":
            rhs = ".scalar Scalar.Corpus.shape"+i
        else:
            check(k == "d","unknown piece")
            size,n,v = tables[int(i)]
            number = "none" if v is None else "(some "+str(v)+")"
            rhs = f".dimension {size} ⟨{n},{number}⟩ (by decide) (by decide)"
        label = "u"+str(len(keys))
        keys[name] = label
        lines.append(f"def {label} : Formula := "+rhs)
        return label
    bodies = []
    for sites,entries in rows:
        bodies.append("  (["+",".join(sites)+"],["+",".join(map(atom,entries))+"])")
    groups = []
    for i in range(0,len(bodies),64):
        label = "g"+str(i)
        lines.append("def "+label+" : List Program := [\n"+",\n".join(bodies[i:i+64])+"]")
        groups.append(label)
    lines.append("def programs : List Program := ["+",".join(groups)+"].flatten")
    lines.append(f"theorem size : programs.length = {len(bodies)} := by rfl")
    lines.append(PROOF)
    return "\n".join(lines)


def primary(files,positions):
    raw = files["ExecutionRows"]
    ids = re.findall(r"  \[(a\d+(?:,a\d+)*)\]",raw)
    fallback, = re.findall(r"def (a\d+) : Slot := \.other$",raw,re.M)
    result = []
    mapping = {}
    for line,row in zip(ids,positions["rows"],strict=True):
        atoms = []
        for label,term in zip(line.split(","),row,strict=True):
            check(mapping.setdefault(label,term) == term and
                  (label == fallback) == (term == ["other"]),"inconsistent slot")
            atoms.append(None if label == fallback else "b"+label[1:])
        result.append(atoms)
    check(len(mapping) == 312 and len(result) == 4651,"base inventory")
    return result
