#!/usr/bin/env python3
"""Derive availability for the remaining reply-bearing operand sites."""
from collections import Counter,defaultdict
import json
from pathlib import Path
import re

import inner_paths as paths
import operand_proofs as proof
import execution_dimensions as dims
from execution_dimensions import abi, check, read

REPORT = "7bedb67d12c6ba9cbf5c852c7118d02a010b30760241897bfcb85ffbfd7c3b7d"
FALSE = ["small 1 ExecutionWrites.e205 = true",
         "allows [] ExecutionWrites.e217 = true",
         "allows (requests .direct) ExecutionWrites.e13 = true",
         "allows (requests (.mask .logical)) ExecutionWrites.e569 = true",
         "allows (requests .it) ExecutionWrites.e137 = true"]
MASKS = {"e13":"sliced","e523":"logical","e569":"bitfield","e570":"bitfield"}


def request_lemma(e,k,args):
    a,b = args[:2]
    kw = json.dumps(k)
    x,y = f"(read r {a})",f"(read r {b})"
    if k=="carry":
        return f"viaCarry r {kw} [] r.carry.toNat rfl"
    if k.endswith("_carry"):
        f = "true" if "t32" in k else "false"
        j = 1 if k.startswith("first") else 2
        return (f"viaCarry r {kw} [{x},{y}] ((ExecutionCarry.pair false ExecutionCarry.sail "
                f"{f} (test {y}) {x}.toNat).{j}) rfl")
    if k.endswith("_shift_tuple"):
        return (f"shift r {kw} {x} {y} (by decide) (bounded r 2 {a} (by decide)) "
                f"(bounded r 5 {b} (by decide))")
    if k=="rounding":
        return f"rounding r {x} (bounded r 2 {a} (by decide))"
    if k=="round_mode":
        return "mode r "+x
    if k.startswith("zUnpredictable") or k in ("fpcr","fpscr"):
        return f"bank r {kw} [] ⟨_,rfl⟩"
    if k=="vfp_imm":
        w = ["e30","e38","e6"].index(b)
        return f"vfp r {x} {y} {w} rfl (by decide) (bounded r 8 {a} (by decide))"
    if k in ("one","half","two"):
        i = ["half","one","two"].index(k)
        return f"constant r {kw} {i} rfl (by decide) (by decide) cond"
    check(e in MASKS,"unexpected request "+e)
    return f"mask r .{MASKS[e]} {kw} (by decide) cond"


def library(source):
    lines = ["import InnerReplies","namespace NiuePay.InnerReplies",
             "open OperandMachine ExecutionWrites",
             "set_option autoImplicit false","set_option maxRecDepth 65536",
             "set_option maxHeartbeats 32000000","noncomputable section"]
    groups = defaultdict(list)
    for e,k,n,args in re.findall(r'^def (e\d+) : Expr := \.oracle "(\w+)" (\d+) (.*)$',source,re.M):
        check(len(args.split())==5 and int(n) in {0,1,2,5},"oracle format")
        group = MASKS.get(e,"width" if k in ("one","half","two") else "direct")
        groups[group].append(e)
        h = ""
        if group=="width":
            h = " (cond : InnerBuiltin.requires r .sve)"
        if e in MASKS:
            h = f" (cond : InnerMasks.Normal .{group} r.word.toNat)"
        term = request_lemma(e,k,args.split())
        lines.append(f"theorem valid_{e} (r : Registers){h} : request r {e} :=\n  {term}")
        lines.append("#print axioms valid_"+e)
    check(len(groups)==5 and sum(map(len,groups.values()))==source.count(".oracle "),"oracle rows")
    lines.append("def direct : List Expr := ["+",".join(groups['direct'])+"]")
    lines.append("def requests : Mode → List Expr\n  | .direct | .it => direct")
    for key in ["width","sliced","logical","bitfield"]:
        mode = ".width" if key=="width" else ".mask ."+key
        lines.append("  | "+mode+" => "+" :: ".join(groups[key])+" :: []")
    lines.append("""theorem verified (r : Registers) (v : Mode) (cond : requirements r v) :
    ∀ e ∈ requests v, request r e := by
  have main : ∀ e ∈ direct, request r e := by
    simp only [direct,List.forall_mem_cons,List.not_mem_nil,false_implies]""")
    lines.append("    exact ⟨"+",".join("valid_"+e+" r" for e in groups["direct"])+",fun _ => trivial⟩")
    lines.append("""  cases v with
  | direct => exact main
  | it => exact main
  | width =>
    simp only [requests,List.forall_mem_cons,List.not_mem_nil,false_implies]
    exact ⟨valid_e137 r cond,valid_e138 r cond,valid_e139 r cond,fun _ => trivial⟩
  | mask kind =>
    cases kind <;>
      simp only [requests,List.forall_mem_cons,List.not_mem_nil,false_implies]
    · exact ⟨valid_e13 r cond,fun _ => trivial⟩
    · exact ⟨valid_e523 r cond,fun _ => trivial⟩
    · exact ⟨valid_e569 r cond,valid_e570 r cond,fun _ => trivial⟩

#print axioms verified
end
end NiuePay.InnerReplies
""")
    return "\n".join(lines)


def program(rows):
    lines = ["import InnerReplyCells","namespace NiuePay.InnerReplies",
             "open OperandMachine OperandSites InnerPaths",
             "set_option autoImplicit false","set_option maxRecDepth 65536",
             "set_option maxHeartbeats 32000000","noncomputable section",
             """structure Ticket where
  decoder : String
  localIndex : Nat
  globalIndex : Nat
  gated : Bool
  mode : Mode
  code : Code
  path : entry code.early mode
"""]
    buckets = [[] for _ in range(4817)]
    for i,(key,local,n,idx,mode,gated,start,*_) in enumerate(rows):
        check(re.fullmatch(r"\w+",key,re.ASCII),"decoder")
        early = f"(InnerPaths.chunk{start//32*32}[{start%32}]'(by decide))"
        chosen = "exact ⟨_,_,_,rfl,_,_,rfl⟩" if mode=="width" else "trivial"
        ref = f"(.mask .{mode})" if mode in MASKS.values() else "."+mode
        lines.append(f'def q{i} : Ticket := ⟨"{key}",{local},{n},{str(gated).lower()},{ref},'
                     f'{early},by {chosen}⟩')
        buckets[idx].append("q"+str(i))
    chunks = []
    for i in range(0,len(buckets),96):
        name = "p"+str(i)
        chunks.append(name)
        data = ",".join("["+",".join(c)+"]" for c in buckets[i:i+96])
        lines.append(f"def {name} : List (List Ticket) := [{data}]")
    lines.append("def table := ["+",".join(chunks)+"].flatten")
    lines.append("""def profile (b : List Ticket) : Profile := b.map (fun x => (x.gated,x.mode))
theorem count : table.flatten.length = 339 := by rfl
theorem certified : validRows OperandCorpus.programs (table.map profile) = true := by decide +kernel
def site (i : Fin 4817) (t : Ticket) : Site := ⟨t.gated,i⟩

theorem enough (i : Fin 4817) (b : List Ticket) (x : Ticket) (r : Registers)
    (found : table[i.val]? = some b) (member : x ∈ b) (ok : requirements r x.mode) :
    atCall (site i x) r :=
  available _ certified _ (profile b) _ _ (by simp [site,found])
    (List.mem_map.mpr ⟨x,member,rfl⟩) ok

theorem from_path {σ : Type} (i : Fin 4817) (b : List Ticket) (x : Ticket)
    (found : table[i.val]? = some b) (member : x ∈ b) (r : Registers)
    (m : Machine σ) (s t : Store σ) (word : m.lengths.word = r.word.toNat)
    (ok : source m x.code.early s = .ok t) (more : condition r x.mode) :
    atCall (site i x) r :=
  enough i b x r found member (InnerReplies.reached m s t _ r word _ x.path ok more)

#print axioms count
#print axioms certified
#print axioms enough
#print axioms from_path
end
end NiuePay.InnerReplies
""")
    return "\n".join(lines)


def calls(x):
    if isinstance(x,list):
        if x and x[0]=="reply":
            yield x[1]
        for child in x:
            yield from calls(child)


TABLES = proof.HERE/"site_tables"


def site_checker(mode,*data):
    return proof.run_checker("reconciliation/site_tables",[mode],data)


def site_module(name):
    return (TABLES/("Inner"+name+"Rows.lean.in")).read_bytes()


def scan(operands,raw):
    parents = {k:dims.pinned(operands/k,proof.SITE_PARENTS[k])[1] for k in ("closure","writes","scalar")}
    scalar = parents["scalar"]["ScalarCorpus.lean"]
    check(scalar==raw["ScalarCorpus.lean"],"scalar parent")
    guards = dict(re.findall(r"^def shape(\d+) : Shape := ⟨\.(\w+)",scalar.decode(),re.M))
    closure = parents["closure"]
    return json.loads(site_checker("scan",closure["programs.json"],closure["locations.json"],
                      parents["writes"]["traces.json"],proof.serialized(guards)))


def coverage(operands,raw,bound):
    bits = [[not gate and not bad,not bad] for gate,bad in scan(operands,raw)]
    return site_checker("coverage",bound["partition.json"],site_module("Coverage"),
                        raw["labels.json"],raw["sites.json"],proof.serialized(bits)).decode()


def verify_codes(source,events):
    def action(op,*args):
        if op=="error":
            return ".raise (.error "+" ".join(map(json.dumps,args))+")"
        if op=="failed":
            return ".raise (.failed "+json.dumps(args[0])+")"
        if op=="compatible":
            return ".compatible "+args[0]
        if op=="helper":
            return ".helper "+json.dumps(args[0])+" "+str(args[1])
        check(op=="require","unknown event")
        return ".require "+args[0]+" "+json.dumps(args[1])
    cells = []
    for _,_,actions,checks,_ in events.values():
        early = ",".join("⟨"+q+","+action(*a)+"⟩" for _,_,q,a in actions)
        final = ",".join(f"⟨{i},{q},{json.dumps(where)}⟩" for i,q,where in checks)
        cells.append(f"⟨[{early}],[{final}]⟩")
    for i in range(0,len(cells),32):
        chunk = f"def chunk{i} : List Code := [\n"+",\n".join(cells[i:i+32])+"]"
        check(source.count(chunk)==1,"event row order")


def plain_sites(operands,joined):
    report,raw = dims.pinned(joined,proof.JOIN_REPORT)
    check(report["model"]==abi.dec.MODEL and report["parents"]["sites"]==proof.SITE_REPORT,
          "incompatible join")
    results = scan(operands,raw)
    bits = [[not gated and not bad,not bad] for gated,bad in results]
    labels,rows = [json.loads(raw[name+".json"]) for name in ("labels","sites")]
    good,remaining = [],[]
    for n,((k,i,target),(flag,code)) in enumerate(zip(labels,rows,strict=True)):
        entry = [k,i,n,code]
        gated,bad = results[code]
        check(not gated or flag,"missing gate")
        if bits[code][flag]:
            good.append(entry)
        else:
            check(bad,"inconsistent flag")
            remaining.append([*entry,bad])
    check(len(bits)==4817 and len(good)==10495 and len(remaining)==740,"availability count")
    files = {k[:-5]:v.decode() for k,v in raw.items() if k.endswith(".lean")}
    files["InnerPlain"] = (proof.HERE/"InnerPlain.lean").read_text()
    files["InnerPlainRows"] = site_checker("plain",proof.serialized(bits),site_module("Plain")).decode()
    info = dict(model=abi.dec.MODEL,join=proof.JOIN_REPORT,available=len(good),remaining=len(remaining),
                programs=sum(v for u,v in bits),gated=sum(v and not u for u,v in bits),
                assumptions=Counter(k for *_,checks in remaining for k in checks))
    return files,dict(available=good,remaining=remaining,verdicts=bits),info


def guarded_sites(joined,closed,early):
    j,jd = dims.pinned(joined,proof.JOIN_REPORT)
    p,pd = dims.pinned(closed,proof.STAGES["plain"]["report"])
    _,ed = dims.pinned(early,paths.REPORT)
    check(j["model"]==p["model"]==abi.dec.MODEL and p["join"]==proof.JOIN_REPORT,"parents")
    files = {}
    for bundle in [jd,pd,ed]:
        for name,body in bundle.items():
            if name.endswith(".lean"):
                check(files.setdefault(name[:-5],body.decode())==body.decode(),"conflicting module")
    labels,sites,headers = [json.loads(jd[k+".json"]) for k in ("labels","sites","headers")]
    events = json.loads(ed["events.json"])
    offsets = {row[0]:n for n,row in enumerate(headers)}
    check(list(events)==list(offsets),"path order")
    verify_codes(files["PathRows"],events)
    pending = json.loads(pd["remaining.json"])
    inputs = [[needs,events[k][2],[]] for k,_,_,_,needs in pending]
    modes = json.loads(site_checker("guards",proof.serialized(inputs)))
    records,remaining = [],[]
    for row,tag in zip(pending,modes,strict=True):
        if tag is None:
            remaining.append(row)
            continue
        k,i,n,idx,_ = row
        pos = offsets[k]
        gate,count = events[k][:2]
        check(labels[n][:2]==[k,i] and sites[n]==[gate,idx] and headers[pos][2:5]==[n-i,count,gate],
              "site index")
        records.append([k,i,n,idx,tag,gate,pos])
    check(len(records)==71 and len(remaining)==669,"guard coverage")
    files["InnerGuarded"] = (proof.HERE/"InnerGuarded.lean").read_text()
    files["InnerGuardedRows"] = site_checker("guarded",proof.serialized(records),site_module("Guarded")).decode()
    info = dict(model=abi.dec.MODEL,parents=dict(join=proof.JOIN_REPORT,plain=proof.STAGES["plain"]["report"],
                paths=paths.REPORT),guards=Counter(row[4] for row in records),remaining=len(remaining))
    return files,dict(guards=records,remaining=remaining),info


def builtin_sites(operands,prior,early):
    parent,raw = dims.pinned(prior,proof.STAGES["guarded"]["report"])
    files = {k[:-5]:v.decode() for k,v in raw.items() if k.endswith(".lean")}
    data = {}
    for kind in ("closure","helpers"):
        _,bundle = dims.pinned(operands/kind,(proof.SITE_PARENTS|proof.STAGES["closure"]["parents"])[kind])
        check(all(files[k[:-5]].encode()==v for k,v in bundle.items() if k.endswith(".lean")),
              "operand parent")
        data.update({k[:-5]:json.loads(v) for k,v in bundle.items() if k.endswith(".json")})
    _,joined = dims.pinned(operands/"sites",proof.SITE_REPORT)
    labels,table = [json.loads(joined[k+".json"]) for k in ("labels","sites")]
    order = {k:n for n,k in enumerate(data["calls"])}
    _,ed = dims.pinned(early,paths.REPORT)
    check(parent["model"]==abi.dec.MODEL and ed["PathRows.lean"]==files["PathRows"].encode(),
          "parent mismatch")
    events = json.loads(ed["events.json"])
    check(list(order)==list(events),"event order")
    verify_codes(files["PathRows"],events)
    rules = list(dict.fromkeys(data["rules"]))
    check(len(rules)==26 and all(f"def rule{i} : Rule := {s}\n" in files["HelperRows"]
                                 for i,s in enumerate(rules)),"rule mapping")
    pending = json.loads(raw["remaining.json"])
    inputs = [[needs,events[k][2],[int(a[1:]) for a in data["programs"][idx][1] if a[0]=="h"]]
              for k,_,_,idx,needs in pending]
    modes = json.loads(site_checker("helpers",proof.serialized(inputs)))
    records,remaining = [],[]
    for row,mode in zip(pending,modes,strict=True):
        if mode is None:
            remaining.append(row)
            continue
        k,i,n,idx,_ = row
        check(labels[n][:2]==[k,i] and table[n][1]==idx and data["calls"][k][i]==idx,"site mismatch")
        gate,count,actions,_,_ = events[k]
        check(gate==table[n][0] and count==len(data["calls"][k]),"wrong call family")
        guard = actions[0][2] if mode=="no15" else ""
        records.append([k,i,n,idx,mode,gate,order[k],guard])
    check(len(records)==330 and len(remaining)==339,"coverage")
    for name in ("InnerBuiltin","InnerBuiltinCells","InnerBuiltinPaths"):
        files[name] = (proof.HERE/(name+".lean")).read_text()
    files["InnerBuiltinRows"] = site_checker("builtin",proof.serialized(records),site_module("Builtin")).decode()
    info = dict(model=abi.dec.MODEL,guarded=proof.STAGES["guarded"]["report"],sites=proof.SITE_REPORT,
                conditions=Counter(row[4] for row in records),remaining=len(remaining))
    return files,dict(covered=records,remaining=remaining),info


def availability(a,plan):
    tree = a.packet/"inputs/new/arm-v9.4-a"
    for name,digest in abi.source.pin.arm(tree,"new")[0]["inputs"]:
        read(tree/name,12<<20,digest)
    read(a.arm/"compiler/fixed/arm-v9.4-a/c/armv9.c",512<<20,abi.dec.MODEL)
    dims.pinned(a.root/"execution-dimensions",dims.REPORT)
    if a.stage=="plain":
        result = plain_sites(a.operands,a.join)
        message = "Discharged operand availability for 10,495 sites."
    elif a.stage=="guarded":
        result = guarded_sites(a.join,a.plain,a.paths)
        message = "Verified 71 additional guarded sites under their machine requirements."
    else:
        result = builtin_sites(a.operands,a.guarded,a.paths)
        message = "Verified helper availability at 330 additional sites, including 299 unconditional cases."
    proof.seal(a,plan["report"],*result,plan["imports"],plan["negative"])
    print(message)


def read_rows(operands,early,prior):
    report,raw = dims.pinned(prior,proof.STAGES["builtin"]["report"])
    files = {k[:-5]:v.decode() for k,v in raw.items() if k.endswith(".lean")}
    _,ed = dims.pinned(early,paths.REPORT)
    check(report["model"]==abi.dec.MODEL and ed["PathRows.lean"]==files["PathRows"].encode(),
          "parent mismatch")
    events = json.loads(ed["events.json"])
    verify_codes(files["PathRows"],events)
    order = {k:i for i,k in enumerate(events)}
    data = {}
    for key in ("closure","writes","sites"):
        _,bundle = dims.pinned(operands/key,proof.SITE_REPORT if key=="sites" else proof.SITE_PARENTS[key])
        check(all(files[k[:-5]].encode()==v for k,v in bundle.items() if k.endswith(".lean")),
              "operand parent")
        for name in ("labels","sites","traces","programs","locations"):
            if name+".json" in bundle:
                data[name] = json.loads(bundle[name+".json"])
    labels,table = data["labels"],data["sites"]
    records = []
    for k,i,n,p,needs in json.loads(raw["remaining.json"]):
        check("reply" in needs and labels[n][:2]==[k,i] and table[n][1]==p,"site mapping")
        gate,count,actions,_,_ = events[k]
        check(gate==table[n][0] and 0<=i<count,"events")
        names,atoms = data["programs"][p]
        histories = [int(a[1:]) for a in atoms if a.startswith("w")]
        histories += [data["locations"][int(a[1:])][-1] for a in names]
        refs = {t:sorted(set(calls(data["traces"][t]))) for t in histories}
        used = sorted(t for t in refs if refs[t])
        keys = sorted({key for t in used for key in refs[t]})
        check(used and keys,"empty requests")
        if "first_bitmasks" in keys:
            mode = {(1,):"sliced",(6,):"sliced",(142,):"logical",
                    (155,156):"bitfield"}[tuple(used)]
            check(sum(a[3][0:2]==["helper","DecodeBitMasks"] for a in actions)==1,"mask site")
        elif {"one","two","half"}.intersection(keys):
            mode = "width"
        elif "IT" in needs:
            mode = "it"
        else:
            mode = "direct"
        records.append([k,i,n,p,mode,gate,order[k],used,keys])
    check(len(records)==339,"reply count")
    files["InnerMasks"] = (proof.HERE/"InnerMasks.lean").read_text()
    files["InnerReplies"] = (proof.HERE/"InnerReplies.lean").read_text()
    files["InnerReplyRequests"] = library(files["ExecutionWritesRows"])
    files["InnerReplyCells"] = (proof.HERE/"InnerReplyCells.lean").read_text()
    files["InnerReplyRows"] = program(records)
    return files,records,labels,table



def audit(operands,early,prior,plain,guards):
    files,records,labels,table = read_rows(operands,early,prior)
    found = [None]*len(labels)
    parents = dict(paths=paths.REPORT,builtin=proof.STAGES["builtin"]["report"],plain=proof.STAGES["plain"]["report"],
                   guarded=proof.STAGES["guarded"]["report"],sites=proof.SITE_REPORT)
    pages = [("replies",records)]
    for name,folder,key in (("plain",plain,"available"),("guarded",guards,"guards"),
                            ("builtin",prior,"covered")):
        _,bundle = dims.pinned(folder,parents[name])
        check(all(files[k[:-5]].encode()==v for k,v in bundle.items() if k.endswith(".lean")),
              "changed predecessor")
        pages.append((name,json.loads(bundle[key+".json"])))
    for name,rows in pages:
        for j,(k,i,n,p,*extra) in enumerate(rows):
            check(found[n] is None and labels[n][:2]==[k,i] and table[n][1]==p,
                  "duplicate or wrong site")
            found[n] = [k,i,p,name,j,extra[0] if extra else "direct"]
    check(len(found)==11235 and all(found),"missing site")
    direct = sum(z[-1]=="direct" for z in found)
    check(direct==11063,"available without input condition")
    info = dict(model=abi.dec.MODEL,parents=parents,sites=len(found),direct=direct,
                modes=Counter(r[4] for r in records),decoders=len({r[0] for r in records}),
                programs=len({r[3] for r in records}),histories=len({t for r in records for t in r[7]}))
    return files,dict(covered=records,partition=found),info


def main():
    cli = proof.parser(__doc__)
    for name in ("operands","paths","builtin","plain","guarded"):
        cli.add_argument("--"+name,type=Path,required=True)
    a = cli.parse_args()
    tree = a.packet/"inputs/new/arm-v9.4-a"
    for name,digest in abi.source.pin.arm(tree,"new")[0]["inputs"]:
        read(tree/name,12<<20,digest)
    read(a.arm/"compiler/fixed/arm-v9.4-a/c/armv9.c",512<<20,abi.dec.MODEL)
    dims.pinned(a.root/"execution-dimensions",dims.REPORT)
    files,tables,info = audit(a.operands,a.paths,a.builtin,a.plain,a.guarded)
    proof.seal(a,REPORT,files,tables,info,"import InnerReplyRows\nopen NiuePay NiuePay.InnerReplies",FALSE)
    print("Verified 339 reply sites and the complete 11,235-site availability partition.")


if __name__=="__main__":
    main()
