"""Independent parsing of AdvSIMD helper arguments and exact Lean site bindings."""
import json
import os
from pathlib import Path
import re
import subprocess

import inner_expand as audit
from inner_expand import abi,base,check,dims,guarded,helpers,paths,proof,read,requests

NAME = "AdvSIMDExpandImm"


def decode(s,c,fields):
    check(s.count(NAME+"(")==c.count("z"+NAME+"(")==1,"nonunique expansion")
    xs, = re.findall(r"let imm64 : bits\(64\) = AdvSIMDExpandImm\(([^;]+)\);",s)
    args = xs.split(", ")
    check(len(args)==3 and args[1]=="cmode","wrong inputs")
    y,handler = re.findall(r"zimm64 = zAdvSIMDExpandImm\(([^;]+)\);\s*"
                           r"if \(have_exception\) \{  goto (end_block_exception_\d+);  }",c)[0]
    check(re.search(handler+r": ;\s+return UNIT;\s*}\s*$",c),"wrong pending exit")
    ys = y.split(", ")
    data = {}
    for dst,a,w,b in re.findall(r"\b(\w+) = \((\w+) << (\d+)\) \| (\w+);",
                                  c[:c.index("zAdvSIMDExpandImm(")]):
        check(dst not in data,"duplicate pack")
        data[dst] = a,int(w),b

    def atom(k):
        if k in ("0b0","0b1"):
            return ["bits",1,int(k,0)],1
        lo,n = fields[k]
        return ["field",lo,n],n

    def source(k):
        if " @ " not in k:
            return atom(k)
        a,b = k.rsplit(" @ ",1)
        if a.startswith("("):
            check(a.endswith(")"),"source grouping")
            a = a[1:-1]
        x,i = source(a)
        y,j = atom(b)
        return ["join",j,x,y],i+j

    def generated(k):
        if k.startswith("UINT64_C("):
            check(k.endswith(")") and k[9:-1] in ("0b0","0b1"),"selector")
            return atom(k[9:-1])
        if k in data:
            a,w,b = data[k]
            x,i = generated(a)
            y,j = generated(b)
            check(w==j,"different field shift")
            return ["join",j,x,y],i+j
        check(k.startswith("z") and k[1:] in fields,"unknown field")
        return atom(k[1:])

    terms = []
    for x,b,n in zip(args,ys,(1,4,8),strict=True):
        a,width = source(x)
        check(generated(b)==(a,n) and width==n,"different triple")
        terms.append(a)
    return args,ys,terms


def piece(t):
    kind,*args = t
    if kind=="bits":
        return f"(.literal {args[0]} {args[1]} (by decide))"
    if kind=="field":
        return "(.field "+helpers.field(args)+")"
    check(kind=="join","unsupported expression")
    return "(.join "+piece(args[1])+" "+piece(args[2])+")"


def bind(parts,records):
    guards,request,path,helper = parts
    events = json.loads(path["events.json"])
    tickets = {x[0]:i for i,x in enumerate(json.loads(guards["guards.json"])) if x[4]=="simd"}
    calls = json.loads(request["requests.json"])
    def frozen(x):
        return tuple(map(frozen,x)) if type(x) is list else x
    check(request["RequestRows.lean"].decode()==requests.module(frozen(calls)),"wrong requests module")
    positions = json.loads(helper["positions.json"])
    rules = json.loads(helper["rules.json"])
    old = {k:(j,arg,r) for j,((k,i,arg),r) in enumerate(zip(positions,rules,strict=True))
           if r.startswith(".simd ") and i==0}
    selected = {k:(i,row) for k,(_,_,es,_,_) in events.items() for i,row in enumerate(es)
                if row[3][0:2]==["helper",NAME]}
    check(len(old)==22 and len(tickets)==5 and
          records.keys()==selected.keys()==old.keys()|tickets.keys(),"wrong event domain")
    rows,shapes,edits = [],{},0
    for j,(k,key,i,a,b,terms) in enumerate(calls):
        if key!=NAME:
            continue
        s,c,fields = records[k]
        expect = decode(s,c,fields)
        check(expect==(a,b,terms) and selected[k][0]==i and
              selected[k][1][2:]==["e32" if k in tickets else "e212",["helper",NAME,i]],
              "row location or arguments")
        syntax = tuple(map(piece,terms))
        index = shapes.setdefault(syntax,len(shapes))
        info = {}
        if k in tickets:
            info.update(ticket=tickets[k])
        else:
            pos,arg,r = old[k]
            check(r==".simd "+" ".join("(.assembled "+p+" (by decide))" for p in syntax),
                  "different execution argument")
            info.update(position=pos,arg=arg)
        rows.append(dict(decoder=k,event=i,request=j,shape=index,terms=terms,**info))
        for left,right in ((s.replace("AdvSIMDExpandImm("+a[0]+", cmode",
                                       "AdvSIMDExpandImm(cmode, "+a[0]),c),
                           (s,c.replace("if (have_exception) {  goto "+re.findall(
                               r"zAdvSIMDExpandImm\([^;]*;\s*if \(have_exception\) \{  goto (\w+)",c)[0],
                              "if (false)")),
                           (s,c.replace("zAdvSIMDExpandImm("+b[0]+", zcmode",
                                        "zAdvSIMDExpandImm("+b[0]+", zop"))):
            try:
                decode(left,right,fields)
            except (ValueError,IndexError):
                edits += 1
            else:
                raise ValueError("accepted changed expansion")
    check(len(rows)==27 and len(shapes)==7 and edits==81,"unexpected coverage")
    return rows,list(shapes),edits


def extract(a,parts):
    tree = a.packet/"inputs/new/arm-v9.4-a"
    data = {k:read(tree/k,12<<20,h).decode() for k,h in abi.source.pin.arm(tree,"new")[0]["inputs"]}
    files = {k:data[k] for k in abi.source.INSTRUCTIONS}
    _,callers = abi.source_syntax(files)
    selectors = abi.dec.read_source(files)
    _,dispatch = dims.pinned(a.arm/"compiler/formals",abi.dec.REPORT)
    bound = json.loads(dispatch["bindings.json"])
    model = read(a.arm/"compiler/fixed/arm-v9.4-a/c/armv9.c",512<<20,abi.dec.MODEL)
    spans = abi.census.index(model)
    sail,c,_ = helpers.read_helpers("\n".join(data.values()),model,spans)
    check('sail_assert(zcbz3461, "src/v8_base.sail:4032.22-4032.23")' in c["UsingAArch32"],
          "wrong assertion")
    records = {}
    for k in json.loads(parts[2]["events.json"]):
        body = callers[k][2]
        emitted = model[spans[k]]
        if NAME+"(" not in body:
            check(b"zAdvSIMDExpandImm(" not in emitted,"unmatched generated expansion")
            continue
        spec = selectors[k]
        fields = dict(zip(spec.args,spec.slices,strict=True))
        check(bound[k]["slices"]==list(map(list,spec.slices)) and
              abi.head(emitted.decode(),k)[0]==", ".join("uint64_t "+abi.encode(n) for n in fields),
              "invalid header")
        records[k] = body,emitted.decode(),fields
    return bind(parts,records)



HEAD = """import InnerExpand
namespace NiuePay.InnerExpand
open InnerPaths InnerRequests OperandMachine
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
noncomputable section

structure Row where
  decoder : String
  event : Nat
  shape : Shape

def Row.site (r : Row) : Site := ⟨r.decoder,name,r.event,terms r.shape⟩
"""

PROOF = """
theorem coverage :
    rows.length = 27 ∧ rows.map Row.site = InnerRequests.sites.filter (fun q => q.name == name) :=
  ⟨rfl,rfl⟩

theorem member (row : Row) (mem : row ∈ rows) : row.site ∈ InnerRequests.sites := by
  have h := List.mem_map_of_mem (f := Row.site) mem
  rw [coverage.2] at h
  exact (List.mem_filter.mp h).1

theorem at_all {σ : Type} (row : Row) (mem : row ∈ rows) (m : Machine σ)
    (h : Handlers σ) (s : Store σ) (r : Registers) :
    let v := supplied row.shape m.lengths.word r
    let a := machine m r h row.decoder
    a.sail name row.event s = sailReply s v ∧
    a.emitted name row.event s = cReply s v :=
  at_request m r h s row.site row.shape rfl rfl (member row mem)

theorem arm_positions :
    arm.map (fun q => ExecutionHelpers.sites[q.2.1]?) =
    arm.map (fun q => some (ExecutionHelpers.Position.mk q.1.decoder 0 q.2.2 (rule q.1.shape))) := by
  rfl

theorem at_arm {σ : Type} (x : Row × Nat × Nat) (mem : x ∈ arm) (m : Machine σ)
    (h : Handlers σ) (s : Store σ) (r : Registers) (word : m.lengths.word = r.word.toNat) :
    let p := ExecutionHelpers.Position.mk x.1.decoder 0 x.2.2 (rule x.1.shape)
    let a := machine m r h x.1.decoder
    let v := ExecutionHelpers.run false ExecutionHelpers.fromSail (inputs r)
      ExecutionHelpers.emittedChoice p.rule
    ExecutionHelpers.sites[x.2.1]? = some p ∧
    a.sail name x.1.event s = sailReply s v ∧ a.emitted name x.1.event s = cReply s v := by
  have sub : arm.map Prod.fst = rows.take 22 := by rfl
  have found : x.1 ∈ rows := by
    have p := List.mem_map_of_mem (f := Prod.fst) mem
    rw [sub] at p
    exact List.mem_of_mem_take p
  have both := at_all x.1 found m h s r
  rw [word,operand] at both
  exact ⟨List.map_inj_left.mp arm_positions x mem,both⟩

theorem vector_identity (r : Registers) (e : Scalar.Inputs) (eq : e.word = r.word.toNat) :
    supplied WIDE r.word.toNat r =
      vector false r (OperandEntry.op e) (OperandEntry.mode e) (OperandEntry.imm e) := by
  unfold supplied
  rw [← eq]
  change vector false r (BitVec.ofNat 1 (OperandEntry.op e).toNat)
    (BitVec.ofNat 4 (OperandEntry.mode e).toNat)
    (BitVec.ofNat 8 (OperandEntry.imm e).toNat) = _
  simp

theorem wide_bound :
    rows.drop 22 = wide.map (fun t => Row.mk t.decoder 1 WIDE) ∧
    wide.all (fun t => decide (t.mode = .simd)) = true := ⟨rfl,by decide +kernel⟩

theorem at_wide {σ : Type} (t : InnerGuarded.Ticket) (mem : t ∈ wide)
    (m : Machine σ) (r : Registers) (h : Handlers σ)
    (word : m.lengths.word = r.word.toNat) :
    InnerGuarded.Environment (machine m r h t.decoder) r t.mode := by
  have p := List.mem_map_of_mem (f := fun y : InnerGuarded.Ticket => Row.mk y.decoder 1 WIDE) mem
  rw [← wide_bound.1] at p
  have q := member _ (List.mem_of_mem_drop p)
  rw [of_decide_eq_true (List.all_eq_true.mp wide_bound.2 _ mem)]
  exact replicate_guard m r h t.decoder WIDE word _ q rfl rfl rfl rfl (vector_identity r)

theorem available {σ : Type} (t : InnerGuarded.Ticket) (mem : t ∈ wide)
    (m : Machine σ) (r : Registers) (h : Handlers σ)
    (word : m.lengths.word = r.word.toNat) (start finish : Store σ)
    (ok : InnerPaths.source (machine m r h t.decoder) t.code.early start = .ok finish) :
    OperandSites.atCall t.site r :=
  InnerGuarded.available t _ start finish r ok (at_wide t mem m r h word)

#print axioms coverage
#print axioms member
#print axioms at_all
#print axioms arm_positions
#print axioms at_arm
#print axioms vector_identity
#print axioms wide_bound
#print axioms at_wide
#print axioms available
end
end NiuePay.InnerExpand
"""


def module(rows,shapes):
    lines = [HEAD]
    for i,xs in enumerate(shapes):
        lines.append(f"def s{i} : Shape := ⟨"+",".join(xs)+",rfl,rfl,rfl⟩")
    for i,r in enumerate(rows):
        lines.append(f'def row{i} : Row := ⟨"{r["decoder"]}",{r["event"]},s{r["shape"]}⟩')
    lines.append("def rows : List Row := ["+",".join("row"+str(i) for i in range(27))+"]")
    lines.append("def arm : List (Row × Nat × Nat) := ["+",".join(
        f'(row{i},{r["position"]},{r["arg"]})' for i,r in enumerate(rows[:22]))+"]")
    lines.append("def wide : List InnerGuarded.Ticket := ["+",".join(
        f'InnerGuarded.q{r["ticket"]}' for r in rows[22:])+"]")
    wide, = {r["shape"] for r in rows[22:]}
    lines.append(PROOF.replace("WIDE","s"+str(wide)))
    return "\n".join(lines)



def extend(work,lean,files,logs):
    env = dict(os.environ,LEAN_PATH=str(work),LEAN_NUM_THREADS="1")
    for name in ("InnerExpand","ExpandRows"):
        (work/(name+".lean")).write_text(files[name])
        out = subprocess.run([lean/"lean","-j1","-s131072","-DwarningAsError=true",
                              "-o",name+".olean",name+".lean"],cwd=work,env=env,
                             capture_output=True,text=True)
        check(out.returncode==0 and not out.stderr,"failed "+name+"\n"+out.stdout[:2000])
        subprocess.run([lean/"leanchecker",name],env=env,cwd=work,check=True)
        logs[name] = out.stdout


def complete(a,files,parts,logs,work,pin):
    rows,shapes,edits = extract(a,parts)
    files["InnerExpand"] = (proof.HERE/"InnerExpand.lean").read_text()
    files["ExpandRows"] = module(rows,shapes)
    if a.out:
        extend(work,a.lean_bin.resolve(),files,logs)
    count = proof.validate(files,logs)
    check(count==394,"different declaration inventory")
    data = {k+".lean":v.encode() for k,v in files.items()}
    data["expansions.json"] = proof.serialized(rows)
    data["shapes.json"] = proof.serialized(shapes)
    report = dict(model=abi.dec.MODEL,helpers=helpers.REPORT,paths=paths.REPORT,
                  requests=requests.REPORT,guarded=guarded.REPORT,operands=base.REPORT,
                  controls=edits,calls=len(rows),shapes=len(shapes),a32=22,a64=5,
                  audited=count,logs=logs,files={k:proof.digest(v) for k,v in data.items()})
    data["report.json"] = proof.serialized(report)
    sha = proof.digest(data["report.json"])
    check(sha==pin,"wrong expansion report "+sha)
    if a.archive:
        check({x.name for x in a.archive.iterdir()}==data.keys(),"different inventory")
        for k,v in data.items():
            check(read(a.archive/k,16<<20)==v,"changed "+k)
    else:
        a.out.mkdir(parents=True,exist_ok=False)
        for k,v in data.items():
            (a.out/k).write_bytes(v)
    print("Checked 27 expansion requests, 81 edits and 394 proof dependencies.",sha)
