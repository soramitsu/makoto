"""Read the normalized MOPS loop terms. Refuse any unhandled event or expression."""
from copy import deepcopy

import effect_mops as mops
from execution_dimensions import check

KINDS = ["cpy","cpyf","set","setg"]
PROLOGUE = ["==",["arg",4],"zMOPSStage_Prologue"]
ACTIVE = ["!=",*PROLOGUE[1:]]


def same(x,y,where):
    check(x==y,"unexpected "+where)


def header(index):
    return ["loop",index,0,["-",["budget",index],1],1]


def finish(program,i,signed,unsigned):
    """Check both exits, delayed prologue X writes and NZCV slices."""
    dispatch,end = program[-2:]
    same(dispatch[:2],["branch",["reply",7]],"option")
    for (loop,exit),expected in zip(dispatch[2:],[signed,unsigned],strict=True):
        same(loop,expected,"loop selector")
        guard = loop[6][0][1]
        same(exit,["branch",[guard[0],[guard[1][0],["exit",loop[1],0]],0],[["cutoff"]],[]],
             "exit guard")
    same(end[:2]+end[3:],["branch",PROLOGUE,[]],"finish guard")
    stores = end[2]
    z = stores[-1][2][1]
    for bit,(reg,row) in enumerate(zip("VCZN",stores[-4:][::-1],strict=True)):
        same(row,["write","zPSTATE.z"+reg,["slice",z,bit,bit]],"flag write")
    registers = [(1,["exit",0,1],3 if i<2 else 2),(0,unsigned[5][1],1)]
    if i<2:
        registers.append((3,unsigned[5][2],2))
    for (reg,a,b),row in zip(registers,stores[:-4],strict=True):
        term = ["ite",["reply",7],a,["exit",unsigned[1],b]]
        same(row,["call",row[1],"zX_set",[["arg",reg],64,term]],"finish register")
    return z


def normalize(x,replace,forward):
    """Assign cursor names to carry slots and project one direction."""
    for old,new in replace:
        if old==x:
            return new
    if type(x)!=list or not x:
        return x
    if x[0]=="ite" and x[1]==forward[0]:
        return normalize(x[2 if forward[1] else 3],replace,forward)
    if x[0]=="branch" and x[1]==forward[0]:
        return normalize(x[2 if forward[1] else 3],replace,forward)
    return [normalize(e,replace,forward) for e in x]


def tag_loop(idx,addr,tag,store):
    j = ["carry",idx,0]
    step = ["-",j,1]
    guard = [">",j,0]
    call = ["call",store,"zAArch64_MemTag_set",
            [["+",addr,["*",step,16]],["reply",10],["reply",tag]]]
    return [[*header(idx),[["DIV","b",16]],[["branch",guard,[call],[]]],
             [["ite",guard,step,j]]],
            ["branch",[">",["exit",idx,0],0],[["cutoff"]],[]]]


def project(i,j,loop,unsigned,z,rev):
    lo = loop[1]
    copy = i<2
    slots = ["r"]
    if j:
        slots += ["d","s"] if copy else ["d"]
    slots += ["n"]
    if copy:
        slots += ["buf"]
    same(loop[:5],header(lo),"loop bounds")
    same(len(loop[5]),len(slots),"carry arity")
    if copy:
        same(loop[5][-1],0,"buffer")
    branch, = loop[6]
    guard = branch[1]
    op = ">" if j else ("!=" if copy else "<")
    coercion = "UInt" if j else "SInt"
    same(branch[:2]+branch[3:],["branch",[op,[coercion,["carry",lo,0]],0],[]],"live")
    raw = branch[2]
    choice = raw[0]
    replacements = [(["carry",lo,k],v) for k,v in enumerate(slots)]
    replacements += [(["reply",choice[1]],"b")]
    if not j:
        replacements += [(unsigned[5][1],"d")]
        if copy:
            replacements += [(unsigned[5][2],"s")]
    direction = None
    if i==0:
        direction = (["==",["slice",z,3,3],0] if j else ["<",["SInt",["carry",0,1]],0])
        d = 2 if j else 1
        same(raw[d][:2],["branch",direction],"direction")
        raw = raw[:d]+raw[d][3 if rev else 2]+raw[d+1:]
    forward = direction,not rev
    events = normalize(raw,replacements,forward)
    write = events.pop()
    same(write[:2]+write[3:],["branch",ACTIVE,[]],"deferred writes")
    stores = []
    registers = [1]+(([0,3] if copy else [0]) if j else [])
    for row,reg in zip(write[2],registers,strict=True):
        same(row[:1]+row[2:3]+row[3][:2],["call","zX_set",["arg",reg],64],"register")
        same(len(row[3]),3,"write arity")
        stores.append([reg,row[3][-1]])
    size = 16 if i==3 else 1
    inputs = ["d","s","n"] if copy else ["d","n",size]
    expected = [["call",mops.CHOICES[int(not copy)],inputs]]
    amount = [coercion,"r"]
    limit = amount if j or rev else ["*",-1,amount]
    expected.append(["call","assert",[["<=","b",limit]]])
    if i==3:
        expected.append(["call","assert",[["==",["slice","b",3,0],0]]])
    upper = ["-",["*","b",8],1]
    valid = (["andThen",["<=",0,upper],["<",upper,8]] if copy else [">=",["*","b",8],0])
    expected.append(["call","assert",[valid]])
    requests = []
    if copy:
        fetch = events[len(expected)]
        src = fetch[3][0]
        requests.append(["load",src])
        expected.append(["call","zMem_read",[src,"b",["reply",12]]])
        if i==1:
            expected.append(["call","assert",[valid]])
        buf = ["with","buf",upper,0,["reply",fetch[1]]]
        value = ["slice",buf,upper,0]
    else:
        value = ["Replicate",["reply",2],"b"]
    dst = events[len(expected)][3][0]
    requests.append(["write",dst,size,"fetched" if copy else "literal"])
    expected.append(["call","zMem_set",[dst,"b",["reply",13 if copy else 10],value]])
    if i==3:
        tag = events[len(expected)][1]
        expected += [["call","zAArch64_AllocationTagFromAddress",[dst]],
                     *tag_loop(lo+1,dst,tag,tag+1)]
        requests.append(["tag",dst])
    same([[e[0],*e[2:]] if e[0]=="call" else e for e in events],expected,"actions")
    after = {}
    for k,(key,row) in enumerate(zip(slots,loop[7],strict=True)):
        same(row,["ite",guard,row[2],["carry",lo,k]],"loop back guard")
        after[key] = normalize(row[2],replacements,forward)
    if copy:
        same(after.pop("buf"),buf,"buffer carry")
    for k in ("d","s"):
        after.setdefault(k,k)
    return dict(kind=KINDS[i],index=lo,option="unsigned" if j else "signed",
                reverse=rev,guard=normalize(guard,replacements,forward),width=size,
                actions=expected,requests=requests,after=after,stores=stores)


def rows(program,i):
    mops.bind(program,i)
    signed,unsigned = mops.nodes(program,"loop")
    same([signed[1],unsigned[1]],[0,2 if i==3 else 1],"loop ids")
    same(signed[5][:2],[unsigned[5][0],unsigned[5][3 if i<2 else 2]],"shared input")
    regs = [(0,64),(3,64),(1,64)] if i<2 else [(0,64),(1,64),(3,8)]
    same(program[:3],[["call",k,"zX_read",[["arg",r],w]] for k,(r,w) in enumerate(regs)],
         "operand order")
    z = finish(program,i,signed,unsigned)
    return [project(i,j,loop,unsigned,z,rev)
            for j,loop in enumerate((signed,unsigned)) for rev in ([False,True] if not i else [False])]


def changes(programs):
    controls = []
    for i,name in enumerate(mops.TARGETS):
        for j in range(2):
            tests = ["choice","guard","back","write-width","register","exit"]
            if i<2:
                tests += ["copy-buffer"]
            if not i:
                tests += ["direction"]
            if i==3:
                tests += ["tag-address"]
            for what in tests:
                code = deepcopy(programs[name])
                loop = list(mops.nodes(code,"loop"))[j]
                ops = loop[6][0][2]
                calls = {c[2]:c[3] for c in mops.nodes(loop[6],"call")}
                if what=="choice":
                    ops[0][3][-1] = 0
                if what=="guard":
                    loop[6][0][1][-1] = 1
                if what=="back":
                    loop[7][0][3][-1] += 1
                if what=="write-width":
                    calls["zMem_set"][1] = 0
                if what=="register":
                    calls["zX_set"][0] = ["arg",4]
                if what=="exit":
                    code[-2][2+j][1][1][-1] = 1
                if what=="copy-buffer":
                    calls["zMem_set"][3][1][4] = 0
                if what=="direction":
                    ops[2 if j else 1][1][-1] = 1
                if what=="tag-address":
                    calls["zAArch64_MemTag_set"][0] = 0
                try:
                    rows(code,i)
                except ValueError as err:
                    controls.append([name,j,what,str(err)])
                else:
                    raise ValueError("accepted "+what)
    return controls


def expression(x):
    if type(x)==list:
        op,left,right = x
        check(op in {"+","-"},"word arithmetic")
        return "("+expression(left)+" "+op+" "+expression(right)+")"
    return {"d":"h.dst","s":"h.src","n":"h.total","r":"h.remaining","b":"word b"}[x]


def emit(row):
    op,coercion,zero = row["guard"]
    same(zero,0,"guard")
    view = {"UInt":"toNat","SInt":"toInt"}[coercion[0]]
    r = expression(coercion[1])+"."+view
    guard = f"decide ({r} {('≠' if op=='!=' else op)} 0)"
    updates = [expression(row["after"][key]) for key in ("d","s","n","r")]
    calls = []
    for name,addr,*args in row["requests"]:
        loc = expression(addr)
        if name=="load":
            calls.append(".load "+loc)
        if name=="write":
            same(args[0],row["width"],"write bytes")
            dst = loc
            calls.append(".write "+loc+" b "+("none" if args[1]=="fetched" else "(some c.data)"))
        if name=="tag":
            # tag_loop has checked j = b DIV 16 and the decrement, offset and exit.
            calls.append(".tag ("+loc+" + word ((b/16-1)*16)) (addressTag "+loc+")")
    updates_text = [".save ."+{0:"d",1:"n",3:"s"}[index]+" "+expression(word)
                    for index,word in row["stores"]]
    tests = [a[2][0] for a in row["actions"] if a[:2]==["call","assert"]]
    lim = tests[0][2]
    remaining = "-"+r if lim[0]=="*" else r
    safe = f"decide (b ≤ {remaining})" if view=="toNat" else f"decide ((b:Int) ≤ {remaining})"
    # The two CPYF assertions guard the same end index. No assertion changes state.
    if tests[-1][0]=="andThen":
        valid = "decide (0 ≤ (b:Int)*8-1 ∧ (b:Int)*8-1 < 8)"
    else:
        valid = "decide (0 ≤ (b:Int)*8)"
        if len(tests)==3:
            valid += " && decide (b % 16 = 0)"
    safe += f" && ({valid}) && decide (0 < b ∧ {dst}.toNat % b = 0)"
    return f"""let b : Nat := {row["width"]}
  ⟨{guard},
   {safe},
   [{",".join(calls)}] ++ (if c.prologue then [] else [{",".join(updates_text)}]),
   ⟨{",".join(updates)}⟩⟩"""


def generate(rows):
    names = {}
    result = ["""import IntegratedOutcome

/-! Per-arm word expressions from the two separately read projections. -/
namespace NiuePay.IntegratedRows
open IntegratedCursor IntegratedStage IntegratedMemory
set_option autoImplicit false
set_option maxHeartbeats 8000000

structure Row where
  enabled : Bool
  checks : Bool
  events : List Request
  next : Head

"""]
    for i,row in enumerate(rows):
        name = "arm"+str(i)
        key = (row["kind"],row["option"],row["reverse"])
        check(key not in names,"duplicate arm")
        names[key] = name+" c h"
        result.append("def "+name+" (c : Config) (h : Head) : Row :=\n  "+emit(row)+"\n\n")
    result.append("def readRow (p : Plan) (c : Config) (h : Head) : Row :=\n  match p.kind with\n")
    for k in KINDS:
        signed,unsigned = [names[k,x,False] for x in ("signed","unsigned")]
        if k=="cpy":
            signed = "(if h.total.toInt < 0 then "+signed+" else "+names[k,"signed",True]+")"
            unsigned = "(if p.mode = .unsignedReverse then "+names[k,"unsigned",True]+" else "+unsigned+")"
        result.append(f"  | .{k} => if signed p then {signed} else {unsigned}\n")
    check(len(names)==10,"control rows")
    result.append("""
def model (p : Plan) (c : Config) (h : Head) : Row :=
  let b := selected p
  ⟨live p h.remaining, safe p h b, requests p c h b ++ update p c (advance p h b),
   advance p h b⟩

theorem projection (p : Plan) (c : Config) (h : Head) : readRow p c h = model p c h := by
  rcases p with ⟨k,m⟩
  have z : word 0 = 0 := rfl
  cases k <;> cases m <;>
    simp [readRow,model,arm0,arm1,arm2,arm3,arm4,arm5,arm6,arm7,arm8,arm9,
      selected,live,safe,bound,requests,update,save,tagLoop,advance,location,reverseAt,
      signed,copy,z,Nat.mod_one,show (Kind.set != Kind.setg) = true by decide]
  all_goals first | rfl | by_cases dir : 0 ≤ h.total.toInt <;> simp [dir,show (h.total.toInt < 0) ↔ ¬ 0 ≤ h.total.toInt by omega]

#print axioms projection
end NiuePay.IntegratedRows
""")
    return "".join(result)
