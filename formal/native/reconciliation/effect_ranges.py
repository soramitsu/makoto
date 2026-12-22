"""Propagate bounds to machine integer narrowing visits in the effect projection."""
from dataclasses import dataclass
import json
import re

import effect_dataflow as data
import effect_graph as graph
import inner_join
import effect_runtime
import effect_values as values
import operand_proofs as proof
from open_operands import abi, check, dims, read

REPORT = "6705454ae2f4665eb483e510ddca46a32682d2f78fec52513e5dbc54323262b8"
IMPORTS = "import EffectRangeRows\nopen NiuePay.EffectRanges"
FALSE = ["fits (.leaf (-9223372036854775809,0)) = true",
         "fits (.node .add (.leaf (0,9223372036854775807)) (.leaf (1,1))) = true",
         "fits (.node .quo (.leaf (0,3)) (.leaf (0,2))) = true",
         "fits (.node .mul (.leaf (-9223372036854775808,0)) (.leaf (-1,0))) = true",
         "fits (.leaf (2,1)) = true"]


class OpenRange(Exception):
    """Keep the unsupported operand visible in the report."""


class Reader(data.C):
    def __init__(self,*args):
        super().__init__(*args)
        self.narrow = []
        self.visited = set()
        self.pending_guard = None
        self.guards = []
        self.assumptions = {}

    def branch(self,test,a,b):
        # The two segment-index checks use one comparison temporary.
        cond = self.env.get(test[1]) if test[0]=="var" else None
        previous = self.pending_guard
        self.pending_guard = a,cond
        result = super().branch(test,a,b)
        self.pending_guard = previous
        return result

    def child(self,block):
        if self.pending_guard and block is self.pending_guard[0]:
            guard = self.pending_guard[1]
            if type(guard)==tuple and guard[0]=="<":
                self.guards.append(guard)
                answer = super().child(block)
                self.guards.pop()
                return answer
        return super().child(block)

    def call(self,key,raw):
        result = super().call(key,raw)
        if key=="CONVERT_OF:mach_int:sail_int":
            self.visited.add(id(raw))
            if self.guards:
                self.assumptions[len(self.narrow)] = tuple(self.guards)
            self.narrow.append(result)
        return result


@dataclass(frozen=True)
class Interval:
    lo: int
    hi: int
    shape: tuple


def leaf(lo,hi):
    check(type(lo)==type(hi)==int and lo<=hi,"bad interval")
    return Interval(lo,hi,("leaf",lo,hi))


def combine(op,x,y):
    a,b,c,d = x.lo,x.hi,y.lo,y.hi
    if op=="add":
        lo,hi = a+c,b+d
    elif op=="sub":
        lo,hi = a-d,b-c
    elif op=="mul":
        corners = a*c,a*d,b*c,b*d
        lo,hi = min(corners),max(corners)
    elif op=="quo" and a>=0 and c>0:
        lo,hi = a//d,b//c
    elif op=="rem" and c>0:
        lo,hi = 0,d-1
    elif op=="least":
        lo,hi = min(a,c),min(b,d)
    elif op=="most":
        lo,hi = max(a,c),max(b,d)
    elif op=="below":
        lo,hi = a,min(b,d-1)
    elif op=="either":
        lo,hi = min(a,c),max(b,d)
    elif op=="ascending":
        lo,hi = a,d
    elif op=="descending":
        lo,hi = c,b
    elif op=="magnitude":
        lo,hi = 0,max(-a,b)
    else:
        raise OpenRange("sign of "+op)
    if lo>hi:
        raise OpenRange("empty loop")
    return Interval(lo,hi,(op,x.shape,y.shape))


class Bounds:
    def __init__(self,sig,body):
        self.sig = sig
        self.name = sig["name"]
        self.frames = {e[1]:e for e in graph.walk(body) if e[0]=="loop"}
        self.reads = {e[1]:e[2] for e in graph.walk(body) if e[0]=="read"}
        self.guards = ()
        self.loops = {e[1]:e[2:5] for e in graph.walk(body) if e[0]=="loop"}
        self.replies = {e[1]:e[2:] for e in graph.walk(body) if e[0]=="call"}

    def width(self,q):
        if not isinstance(q,tuple):
            raise OpenRange("untyped bit literal")
        op = q[0]
        if op=="arg":
            typ = self.sig["parameters"][q[1]][2]
            m = re.fullmatch(r"bits\((\d+)\)",typ)
            if m:
                return int(m[1])
        if op=="slice":
            if all(type(n)==int for n in q[2:]):
                return q[2]-q[3]+1
            if q[3]==0:
                return self.expr(q[2]).hi+1
        if op=="Elem_read":
            return self.expr(q[-1]).hi
        if op=="ite":
            return max(self.width(q[2]),self.width(q[3]))
        if op=="Zeros":
            return self.expr(q[1]).hi
        if op=="get_BS" and q[1][0]=="reply" and self.reads.get(q[1][1]) in ("zGMID_EL1","zDCZID_EL0"):
            return 4
        if op=="field" and q[2]==0 and q[1][0]=="reply":
            name,args = self.replies[q[1][1]]
            if name=="zSignedSatQ":
                return self.expr(args[1]).hi
        if (op=="+" and type(q[1])==type(q[2])==tuple and q[1][0]==q[2][0]=="slice" and
                q[1][2:]==q[2][2:]==(55,0)):
            return 56
        if op=="@":
            return self.width(q[1])+self.width(q[2])
        if op=="reply":
            name,args = self.replies[q[1]]
            if name in ("zX_read","zSignedSat","zSat"):
                return self.expr(args[1]).hi
            if name=="zR_read":
                return 32
            if name=="zShift":
                return self.width(args[0])
            if name=="zMemU_read":
                return 8*self.expr(args[1]).hi
            if name=="zAArch64_AllocationTagFromAddress":
                return 4
            if name in ("zCPYPreSizzeChoice","zCPYPostSizzeChoice","zSETPreSizzeChoice"):
                return 64
            raise OpenRange("width of "+name)
        raise OpenRange("width of "+op)

    def expr(self,q):
        if type(q)==int:
            return leaf(q,q)
        if type(q)!=tuple:
            raise OpenRange("non-integer literal")
        op = q[0]
        ops = {"+":"add","-":"sub","*":"mul","DIV":"quo","MOD":"rem",
               "Min":"least","Max":"most","ite":"either"}
        if op in ops:
            return combine(ops[op],self.expr(q[-2]),self.expr(q[-1]))
        if op=="Abs":
            return combine("magnitude",self.expr(q[1]),leaf(0,0))
        if op=="index":
            a,b,inc = self.loops[q[1]]
            return combine("ascending" if inc==1 else "descending",self.expr(a),self.expr(b))
        if op=="arg":
            name = self.sig["parameters"][q[1]][0].removesuffix("__arg")
            vs = self.sig["finite"].get(name)
            if vs:
                return leaf(min(vs),max(vs))
            if name=="datasize":
                return leaf(1,2048)
            if name in ("position","elements","regs","pairs","elements_per_container","containers"):
                return leaf(0,65535)
            raise OpenRange("unbounded argument "+name)
        if op in ("UInt","SInt"):
            # In the four projected MOPS bodies all signed count, stage
            # and pre/post-size bitvectors are 64-bit quantities.
            if op=="SInt" and self.name.startswith("execute_aarch64_instrs_memory_mcpymset_"):
                w = 64
            else:
                w = self.width(q[1])
            if not 0<w<=2048:
                raise OpenRange("width outside profile")
            if op=="SInt":
                return leaf(-(1<<(w-1)),(1<<(w-1))-1)
            unsigned = leaf(0,(1<<w)-1)
            for _,lhs,rhs in self.guards:
                if lhs==q:
                    unsigned = combine("below",unsigned,self.expr(rhs))
            return unsigned
        if op=="reply":
            name,args = self.replies[q[1]]
            if name=="zLastActiveElement":
                return leaf(-1,255)
            if name=="zCeilPow2":
                size = self.expr(args[0])
                if 1<=size.lo<=size.hi<=1024:
                    return leaf(1,1024)
            raise OpenRange("result of "+name)
        if op=="<<" and q[2]==3:
            return combine("mul",self.expr(q[1]),leaf(8,8))
        if op==">>" and q[2]==4:
            return combine("quo",self.expr(q[1]),leaf(16,16))
        if op=="pow2":
            v = self.expr(q[1])
            if (v.lo,v.hi)==(0,15):
                return leaf(1,32768)
        if op in ("exit","carry"):
            return self.counter(q)
        raise OpenRange("operator "+op)

    def counter(self,q):
        # Range of the stepped integer cells. Counter increments use
        # mathematical integers, independently of packed vector updates.
        _,i,j = q
        _,_,lo,hi,inc,initial,_,back = self.frames[i]
        if lo!=0 or inc!=1:
            raise OpenRange("nonstandard induction")
        steps = max(0,self.expr(hi).hi+1)
        if initial[j]==0 and back[j][0]=="ite" and back[j][2:]==(("+",("carry",i,j),1),("carry",i,j)):
            return leaf(0,steps)
        if back[j]==("+",("carry",i,j),1):
            base = self.expr(initial[j])
            return leaf(base.lo,base.hi+steps)
        if self.name=="execute_aarch64_instrs_integer_arithmetic_rev" and i==1 and j in (0,2):
            # The outer byte cursor advances by eight per inner round.
            outer = self.frames[0]
            check(outer[2]==0 and outer[4]==1 and outer[5][1]==0 and
                  outer[7][1]==("exit",1,2) and initial[2]==("carry",0,1) and
                  back[2]==("+",("carry",1,2),8) and back[0]==("-",("carry",1,0),8) and
                  initial[0]==("+",initial[2],("*",hi,8)),"REV byte cursor")
            total = max(0,self.expr(outer[3]).hi+1)*steps
            return leaf(-8*steps,8*(total+steps))
        raise OpenRange("unknown counter")


def classify(sig,body,operands,shapes,guards=None):
    context = Bounds(sig,body)
    rows = []
    for i,term in enumerate(operands):
        context.guards = (guards or {}).get(i,())
        try:
            iv = context.expr(term)
            if not -(1<<63)<=iv.lo<=iv.hi<(1<<63):
                raise OpenRange("machine range")
            label = shapes.setdefault(iv.shape,len(shapes))
        except OpenRange as missing:
            label = str(missing)
        rows.append((term,label))
    return rows


def lean(patterns):
    def code(q):
        op,x,y = q
        if op=="leaf":
            return f"(.leaf ({x},{y}))"
        return f"(.node .{op} {code(x)} {code(y)})"

    groups = []
    lines = ["""import EffectRanges
namespace NiuePay.EffectRanges
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000
"""]
    for i in range(0,len(patterns),24):
        name = f"batch{i}"
        groups.append(name)
        lines.append(f"def {name} : List Expr := ["+
                     ",\n  ".join(map(code,patterns[i:i+24]))+"]")
        lines.append(f"theorem {name}_ok : {name}.all fits = true := by decide +kernel")
    lines.append("def batches := ["+",".join(groups)+"]")
    lines.append("theorem checked : batches.all (·.all fits) = true := by")
    lines.append("  simp only [batches,List.all_cons,List.all_nil,Bool.and_true,\n    "+
                 ",".join(g+"_ok" for g in groups)+"]")
    lines.append("""theorem converted {e : Expr} {n : Int} (mem : e ∈ batches.flatten)
    (h : Eval e n) : (BitVec.ofInt 64 n).toInt = n := by
  obtain ⟨b,mb,me⟩ := List.mem_flatten.mp mem
  exact exactCast h (List.all_eq_true.mp (List.all_eq_true.mp checked _ mb) _ me)

#print axioms checked
#print axioms converted
end NiuePay.EffectRanges
""")
    return "\n".join(lines)


def registers(packet):
    tree = packet/"inputs/new/arm-v9.4-a"
    pins = abi.source.pin.arm(tree,"new")[0]["inputs"]
    rows = []
    for name,pin in pins:
        for line in read(tree/name,12<<20,pin).decode().splitlines():
            if line.startswith(("bitfield GMID_EL1_Type ","bitfield DCZID_EL0_Type ")):
                rows.append(line)
    check(sorted(rows)==["bitfield DCZID_EL0_Type : bits(64) = {DZP : 4..4, BS : 3..0}",
                         "bitfield GMID_EL1_Type : bits(64) = {BS : 3..0}"],"tag fields")


def collect(sigs,targets,c,names,writes,labels,sites):
    rows,shapes,guards,missing,by = {},{},{},[],{}
    controls = []
    physical = 0
    for k in sorted(targets):
        sig = sigs[k]
        machine = Reader(sig,names,writes)
        machine.block(c[k])
        # Argument tuples stay alive in the parsed body. Equal expressions
        # at different locations must each receive a visit.
        nodes = [id(q[2]) for q in graph.walk(c[k])
                 if q[:2]==("call","CONVERT_OF:mach_int:sail_int")]
        check(len(nodes)==len(set(nodes)) and set(nodes)==machine.visited,"unvisited cast "+k)
        physical += len(nodes)
        if not machine.narrow:
            continue
        body = tuple(machine.out)
        check(proof.serialized(data.normalize(body))==proof.serialized(targets[k]),"changed body")
        table = classify(sig,body,machine.narrow,shapes,machine.assumptions)
        rows[k] = table
        if machine.assumptions:
            guards[k] = machine.assumptions
        params = set()
        for q in graph.walk(tuple(machine.narrow)):
            if q[0]=="arg":
                p = sig["parameters"][q[1]]
                name = p[0].removesuffix("__arg")
                if p[2].startswith("int(") and name not in sig["finite"]:
                    params.add((q[1],name))
        by[k] = sorted(params)
        for i,(term,n) in enumerate(table):
            if type(n)!=int:
                missing.append((k,i,n))
        if k in ("zexecute_TBLQ_Z_ZZ__","zexecute_TBXQ_Z_ZZ__"):
            weaker = classify(sig,body,machine.narrow,{})
            refused = [i for i,(_,err) in enumerate(weaker) if err=="machine range"]
            check(len(refused)==1 and refused[0] in machine.assumptions,"unobserved guard")
            controls.append((k,refused[0]))
    check(physical==16850,"physical narrowings")
    check(len(controls)==2,"two guarded tables")
    formals = [[j,idx,p,n] for j,((_,_,k),(_,idx)) in enumerate(zip(labels,sites,strict=True))
               for p,n in by.get(k,[])]
    check(len(formals)==721 and len(set(x[0] for x in formals))==662,"producer inventory")
    return dict(operands=rows,patterns=list(shapes),guards=guards,formals=formals,
                controls=controls,missing=missing)


def main():
    a = graph.iv.options(__doc__,["packet","arm","inner","values","runtime"])
    _,r = dims.pinned(a.runtime,effect_runtime.REPORT)
    _,v = dims.pinned(a.values,values.REPORT)
    _,join = dims.pinned(a.inner/"join",inner_join.REPORT)
    registers(a.packet)
    sigs,labels,texts,bodies = graph.inputs(a)
    check(sum(bodies[k].count("CONVERT_OF(mach_int, sail_int)") for k in json.loads(v["targets.json"]))==16850,
          "raw narrowing count")
    _,c,names,writes,_ = graph.parse(sigs,texts,bodies)
    tables = collect(sigs,json.loads(v["targets.json"]),c,names,writes,labels,json.loads(join["sites.json"]))
    visits = sum(map(len,tables["operands"].values()))
    report = dict(values=values.REPORT,runtime=effect_runtime.REPORT,join=inner_join.REPORT,
                  targets=len(tables["operands"]),visits=visits,patterns=len(tables["patterns"]),
                  missing=len(tables["missing"]),producerPositions=len(tables["formals"]))
    print(report,flush=True)
    check((report["targets"],visits)==(2146,16854) and not tables["missing"],
          "incomplete narrowings "+str(tables["missing"][:10]))
    files = {k:r[k+".lean"].decode() for k in ("EffectProgram","EffectRuntime")}
    files["EffectRanges"] = (proof.HERE/"EffectRanges.lean").read_text()
    files["EffectRangeRows"] = lean(tables["patterns"])
    proof.seal(a,REPORT,files,tables,report,IMPORTS,FALSE)


if __name__=="__main__":
    main()
