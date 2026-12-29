#!/usr/bin/env python3
"""Extract the pinned Arm Sail and generated C wrappers and recheck theorems."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import stat
import subprocess
import tempfile

from decode_syntax import flatten, require
from top_reader import ControlReader, PROCS, parse
from top_lower import ABI, PREDICATES, Lower

HERE = Path(__file__).resolve().parent
MODEL = "ab457ba8338739e152a52cc057c2b1f256776736fba93196a8bc6d40ac839748"
SOURCES = {
    "elfmain.sail": "c7f67c4cdfe04b1da0f38ab000e89a4a47968fa0cff7bee7ad2aedba489161f8",
    "fetch.sail": "04a7da0f6e7dcd9ab7a8da81a60389867ceaccba58c6c31264445fec3ef940f9",
    "prelude.sail": "933e3d7529bc6a9518b6b2b346174f488a0517a3fd2383da1595ee71353c5ba2",
    "v8_base.sail": "fd821c10dc096e4c4e5191f57aae5c73c6c90a686d7173509657b7f7dd379ee7",
}


def digest(data):
    return sha256(data).hexdigest()


def checked(path, pin):
    require(stat.S_ISREG(path.lstat().st_mode), "expected regular file "+str(path))
    raw = path.read_bytes()
    require(digest(raw)==pin, "wrong input "+path.name)
    return raw


def depth_plan():
    return json.loads(checked(HERE/"top_depth.json", "273c0f96efd4fe475ead75c35a25853c49132020f62a7c66d2812fc786c0888a"))


def source(text, name):
    matches = list(re.finditer(r"^function "+re.escape(name)+r"\b", text, re.M))
    require(len(matches)==1,"expected one definition "+name)
    start = matches[0].start()
    return text[start:text.index("\n}",start)+2]


def c_index(model):
    head = re.compile(rb"^(?:static )?(?:(?:enum|struct) )?\w+ (z\w+)\([^;\n]*\)(?:\n| )\{\n", re.M)
    spans = {}
    end = 0
    for m in head.finditer(model):
        name = m[1].decode("ascii")
        require(name not in spans and m.start()>=end, "ambiguous definition "+name)
        end = model.index(b"\n}\n",m.end()-1)+2
        spans[name] = slice(m.start(),end)
    return spans


def predicate(name, tag, src, generated):
    pat = r"^function "+name+r" ex = match ex \{ Error_"+tag+r"\("+(
        "_" if name=="IsSEE" else "")+r"\) => true, _ => false \}$"
    require(len(re.findall(pat,src,re.M))==1, "exception predicate "+name)
    rd = ControlReader(generated,True)
    require(rd.c_head() == ("bool","z"+name,(("struct zexception","zex"),)), "predicate ABI")
    code = flatten(rd.block())
    require(rd.peek()=="<end>","predicate tail")
    # Resolve the actual C gotos for both possible results of the tag test.
    for matched in (True,False):
        env = {}
        i = 0
        while i < len(code):
            op = code[i]
            i += 1
            if op[0]=="test":
                require(op[1]==("!=",("var","zex.kind"),("var","Kind_zError_"+tag)),
                        "wrong discriminator "+name)
                if matched:
                    i = op[2]
            elif op[0]=="jump":
                require(op[1]>=i,"back edge")
                i = op[1]
            elif op[0]=="declare":
                require(op[2]=="bool", "predicate temporary")
                env[op[1]] = None
            elif op[0]=="assign":
                require(op[1] in env and op[2] in (("var","true"),("var","false")),
                        "predicate assignment")
                env[op[1]] = op[2] == ("var","true")
            elif op[0]=="return":
                require(op[1][0]=="var" and env[op[1][1]] is matched, "wrong predicate outcome")
                break
            else:
                raise ValueError("unsupported predicate statement")
        else:
            raise ValueError("predicate fell through")


def inputs(arm, generated):
    src = {name: checked(arm/"src"/name,pin).decode() for name,pin in SOURCES.items()}
    code = checked(generated,MODEL)
    index = c_index(code)
    c = {}
    signatures = {}
    for name,(result,types) in ABI.items():
        raw = code[index["z"+name]]
        head = raw.partition(b"\n")[0].decode()
        reader = ControlReader(head,True)
        got,callee,args = reader.c_head()
        require(got == result and callee=="z"+name and types==tuple(k for k,_ in args)
                and reader.peek()=="<end>","C signature "+name)
        signatures[name] = head
        if name in PROCS:
            c[name] = raw.decode()
    s = {name:source(src["elfmain.sail" if name=="step_model" else "fetch.sail"],name)
         for name in PROCS}
    for name,tag in PREDICATES.items():
        predicate(name,tag,src["prelude.sail"],code[index["z"+name]].decode())
    require(re.sub(r"\s+","",source(src["v8_base.sail"],"PC_read"))
            == "functionPC_read()={return(_PC)}","PC getter")
    require(re.sub(r"\s+","",source(src["fetch.sail"],"ThisInstrLength"))
            == "functionThisInstrLength()={return(if__ThisInstrEnc==__T16then16else32)}",
            "source instruction length")
    require(b"enum z__InstrEnc { z__A64, z__A32, z__T16, z__T32 };" in code
            and b"enum zBranchType { zBranchType_DIRCALL, zBranchType_INDCALL, zBranchType_ERET, "
            b"zBranchType_DBGEXIT, zBranchType_RET, zBranchType_DIR, zBranchType_INDIR, "
            b"zBranchType_EXCEPTION, zBranchType_TMFAIL, zBranchType_RESET, zBranchType_UNKNOWN };" in code,
            "enum order")
    require(re.search(rb"\b(zcbz\d+) = z__A64;\s+end_function_\d+: ;\s+return \1;",
                      code[index["zundefined___InstrEnc"]]),"undefined encoding")
    return s,c,signatures


def lower(name,txt,c):
    fn = parse(name,txt,c,ABI[name])
    compiler = Lower(fn)
    tree = compiler.run()
    return tree, {"sha256":digest(txt.encode()), "instructions":len(fn.instructions),
                  "visited":len(compiler.visited), "parameters":fn.parameters}


def guarded(tree):
    if not isinstance(tree,tuple) or not tree:
        return tree
    if tree[0] in ("unmatched","discard"):
        return ("outside","pending")
    if tree[0]=="advance":
        return ("test",("eq",("reg","enc"),("lit",2)),("outside","shortPC"),
                ("advance",True,guarded(tree[2])))
    return tuple(guarded(t) for t in tree)


def lower_all(s,c):
    programs = [{},{}]
    stats = {}
    for name in PROCS:
        stats[name] = {}
        for emitted,txt in enumerate((s[name],c[name])):
            tree,info = lower(name,txt,bool(emitted))
            programs[emitted][name] = tree
            stats[name]["c" if emitted else "sail"] = info
        require(guarded(programs[0][name])==guarded(programs[1][name]),"tree mismatch "+name)
    return programs,stats


def term(t):
    tag = t[0]
    if tag == "reg":
        return "(.reg ."+t[1]+")"
    if tag in ("tag","payload"):
        return "."+tag
    require(tag in ("lit","arg","answer","slice","pipe","cat","add32","add64","eq","lt"),
            "unrendered term "+str(t))
    args = " ".join(str(x) if type(x)==int else term(x) for x in t[1:])
    return "(."+tag+" "+args+")"


class Trees:
    def __init__(self):
        self.ids = {}
        self.nodes = []

    def intern(self,t):
        if t in self.ids:
            return self.ids[t]
        k = t[0]
        if k in ("test","call"):
            row = (*t[:-2],self.intern(t[-2]),self.intern(t[-1]))
        elif k in ("reset","advance","write","unmatched","discard"):
            row = (*t[:-1],self.intern(t[-1]))
        else:
            row = t
        node = len(self.nodes)
        self.nodes.append(row)
        self.ids[t] = node
        return node

    @staticmethod
    def render(node):
        k,*a = node
        if k=="ret":
            return ".ret "+term(a[0])+" "+term(a[1])
        if k=="stop":
            return ".stop"
        if k=="raise":
            return ".propagate"
        if k=="outside":
            return ".outside ."+a[0]
        if k=="call":
            name,args,y,n = a
            op = ("(.inner ."+PROCS[name]+")" if name in PROCS
                  else '(.outer "' + name + '")')
            return f".call {op} [{', '.join(map(term,args))}] n{y} n{n}"
        if k=="test":
            return f".test {term(a[0])} n{a[1]} n{a[2]}"
        if k=="write":
            return f".write .{a[0]} {term(a[1])} n{a[2]}"
        if k=="advance":
            return f".advance {str(a[0]).lower()} n{a[1]}"
        require(k in ("reset","unmatched","discard"),"unrendered control")
        return f".{k} n{a[0]}"


def module(programs):
    lines = ["import TopControl", "", "namespace NiuePay.TopControl",
             "set_option autoImplicit false", "set_option maxHeartbeats 4000000", ""]
    dag = Trees()
    roots = {name:{k:dag.intern(t) for k,t in prog.items()}
             for name,prog in zip(("sail","generated"),programs)}
    for i,node in enumerate(dag.nodes):
        lines.append(f"def n{i} : Tree := {dag.render(node)}")
    for name,functions in roots.items():
        lines += ["", "def "+name+" : Program"]
        lines += [f"  | .{PROCS[proc]} => n{idx}" for proc,idx in functions.items()]
    lines += ["", "theorem same : checked generated = checked sail := by",
              "  funext proc", "  cases proc <;> rfl", "",
              "end NiuePay.TopControl", ""]
    return "\n".join(lines),{"roots":roots, "nodes":dag.nodes}


# Exercise the readers and normal forms *after* the genuine bytes have been
# authenticated. Each edit is local to a private copy of one complete span.
EDITS = (
    ("lost cycle", True, "step_model", "z__CycleEnd(UNIT)", "UNIT"),
    ("uncaught top exception", True, "step_model",
     "if (have_exception) {  goto end_block_exception_154270;", "if (false) {  goto end_block_exception_154270;"),
    ("wrong SEE reset", True, "step_model", "INT64_C(-1)", "INT64_C(1)"),
    ("request bit", False, "__TopLevel", "take_IRQ = true", "take_IRQ = false"),
    ("lost reset write", True, "__TopLevel", "zBranchtypetaken = zBranchType_UNKNOWN;",
     "zBranchtypetaken = zBranchType_RESET;"),
    ("dropped SError payload", True, "__TopLevel",
     "zAArch64_TakePhysicalSErrorException(ziesb_req)", "zAArch64_TakePhysicalSErrorException(false)"),
    ("SError discriminator", True, "__TopLevel", "!= Kind_zError_SError", "!= Kind_zError_ExceptionTaken"),
    ("rethrow cleared", True, "__TopLevel", "have_exception = true;", "have_exception = false;"),
    ("cycle family", True, "__CycleEnd", "zAArch64_PMUCycle(", "zAArch32_PMUCycle("),
    ("debug outside try", True, "__InstructionExecute", "zCheckPendingExceptionCatch(true)",
     "zCheckPendingExceptionCatch(false)"),
    ("pipe bit", False, "__InstructionExecute", "PipeAdv = 0b1", "PipeAdv = 0b0"),
    ("retirement event", False, "__InstructionExecute", "PMU_EVENT_INST_RETIRED", "PMU_EVENT_INST_SPEC"),
    ("wrong decoded operand", True, "__InstructionExecute", "z__DecodeExecute(zenc, zinstr)",
     "z__DecodeExecute(zenc, zpc)"),
    ("suppressed post hook", True, "__InstructionExecute", "zSPEPostExecution(UNIT)", "UNIT"),
    ("other PC step", True, "__InstructionExecute", "INT64_C(4)", "INT64_C(8)"),
    ("misrouted fetch throw", True, "__InstructionExecute",
     "goto end_block_exception_154103;", "goto end_block_exception_154104;"),
    ("wrong fetch PC", True, "__FetchInstr", "&zghz3262544, z_PC", "&zghz3262544, zpc"),
    ("wrong fetch width", True, "__FetchInstr", "z_PC, INT64_C(4)", "z_PC, INT64_C(2)"),
    ("changed Thumb threshold", False, "__FetchInstr", "0b11101", "0b11100"),
    ("swapped halfwords", False, "__FetchInstr", "hw1 @ hw2", "hw2 @ hw1"),
    ("bad descriptor", True, "__FetchInstr", "zghz3262535, true", "zghz3262535, false"),
    ("wrong opcode option", True, "__CheckForEmulatorTermination", "!= Kind_zSome", "== Kind_zSome"),
    ("condition constant", False, "__DefaultCond", "0xE", "0xD"),
    ("lost opcode", True, "__SetThisInstrDetails", "z__ThisInstr = zopcode;", "z__ThisInstr = zcond;"),
    ("wrong retry test", True, "__DecodeExecute", "zIsSEE(zexn)", "zIsUNDEFINED(zexn)"),
    ("wrong retry target", False, "__DecodeExecute", "if IsSEE(exn)", "if IsExceptionTaken(exn)"),
    ("wrong encoding arm", True, "__TryDecodeExecute", "zExecuteA64(zinstr)", "zExecuteA32(zinstr)"),
    ("Thumb slice", True, "__TryDecodeExecute", "64 - 16", "64 - 15"),
    ("changed dispatch call", True, "ExecuteA64", "z__DecodeA64(zghz3262506, zinstr)",
     "z__DecodeA32(zghz3262506, zinstr)"),
    ("changed dispatch word", True, "ExecuteA64", "z__DecodeA64(zghz3262506, zinstr)",
     "z__DecodeA64(zghz3262506, z_PC)"),
    ("changed dispatch PC", True, "ExecuteA64", "&zghz3262507, z_PC", "&zghz3262507, zinstr"),
    ("changed ABI", True, "ExecuteT16", "uint64_t zinstr", "int64_t zinstr"),
    ("bad helper throw arm", False, "ExecuteT32__1", "IsUNDEFINED(exn)", "IsSEE(exn)"),
    ("wrong A32 callee", False, "ExecuteA32", "__DecodeA32(", "__DecodeT32("),
)


def controls(s,c,programs):
    result = {}
    guarded_refs = {k:guarded(t) for k,t in programs[0].items()}
    for title,emitted,name,before,after in EDITS:
        raw = (c if emitted else s)[name]
        require(before in raw and before!=after, "inactive edit "+title)
        try:
            altered = lower(name,raw.replace(before,after,1),emitted)[0]
        except ValueError as ex:
            result[title] = "rejected by reader or binding check ("+str(ex)+")"
        else:
            require(guarded(altered)!=guarded_refs[name], "surviving edit "+title)
            result[title] = "distinct guarded tree"
    require(len(result)==len(EDITS),"duplicate control")
    return result


PROOF_NAMES = [
    "eval_refines","run_refines","agree","linked_agree","same","correspondence",
    "dispatch_correspondence","default_a64","enter_a64","Paths.transfer",
    "Paths.ordinary_a64","Paths.branch_a64","Paths.retry_a64","Paths.no_third_attempt",
    "Paths.physical_serror","Paths.uncaught","Paths.pending","Paths.thumb_boundary",
]
PREFIX = "NiuePay.TopControl."


def kernel(lean_bin,out,negatives,extra,corrected=False):
    import top_correction
    lean_bin = lean_bin.resolve()
    env = dict(os.environ,LEAN_PATH=str(out),LEAN_NUM_THREADS="1")
    fixes = top_correction.THEOREMS + depth_plan()["theorems"] if corrected else []
    names = [PREFIX+n for n in PROOF_NAMES+fixes+extra]
    modules = ["TopControl","TopWrappers","TopPaths"]
    if corrected:
        modules += ["TopRepair","TopCorrected","TopDepth"]
    if extra:
        modules += ["TopProbe"]
    axioms = "import "+modules[-1]+"\n" + "".join(
        "#print axioms "+name+"\n" for name in names)
    (out/"TopAxioms.lean").write_text(axioms)
    flags = [str(lean_bin/"lean"),"-j1","-s262144","-M3000","-DwarningAsError=true"]
    checks = []

    def execute(cmd,bad=False):
        task = subprocess.run(cmd,cwd=out,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                              text=True)
        checks.append({"command":[Path(cmd[0]).name,*cmd[1:]],"status":task.returncode,
                       "log":task.stdout})
        (out/"lean.json").write_text(json.dumps(checks,indent=2,ensure_ascii=False)+"\n")
        if bad:
            require(task.returncode>0 and "Tactic \x60rfl\x60 failed" in task.stdout,
                    "negative proof did not fail by definitional equality\n"+task.stdout[:600])
        else:
            require(task.returncode==0, "proof failed "+str(cmd)+"\n"+task.stdout[:1200])
        return task.stdout

    version = execute([str(lean_bin/"lean"),"--version"]).strip()
    for name in modules:
        execute([*flags,"-o",name+".olean",name+".lean"])
        execute([str(lean_bin/"leanchecker"),name])
    output = execute([*flags,"TopAxioms.lean"])
    ledger = {}
    for line in output.splitlines():
        m = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^]]*)\])",line)
        require(m and m[1] not in ledger,"unexpected axiom output "+line)
        deps = m[2].split(", ") if m[2] else []
        require(set(deps)<={"propext","Quot.sound","Classical.choice"}, "extra axiom "+line)
        ledger[m[1]]=deps
    require(list(ledger)==names, "incomplete proof ledger")
    bad = out/"TopBad.lean"
    for _,negative in negatives:
        bad.write_text(negative)
        execute([*flags,bad.name],bad=True)
        bad.unlink()
    for name in modules:
        (out/(name+".olean")).unlink()
    return {"lean":version,"modules":modules,"axioms":ledger,
            "negative":[label for label,_ in negatives]}


def write_json(path,value):
    path.write_text(json.dumps(value,indent=2,sort_keys=True,ensure_ascii=False)+"\n")


def compile_packet(args):
    out=args.output.resolve()
    out.mkdir(parents=True,exist_ok=False)
    s,c,signatures=inputs(args.arm,args.model)
    programs,stats=lower_all(s,c)
    lean,dag=module(programs)
    # The excluded path is still retained, including the extra post call.
    require(("unmatched",dag["nodes"].index(("raise",))) in dag["nodes"],"missing source rethrow")
    raised = dag["nodes"].index(("raise",))
    post = dag["nodes"].index(("call","SPEPostExecution",(),raised,raised))
    require(("discard",post) in dag["nodes"], "missing pending C post hook")
    edits=controls(s,c,programs)
    altered = c["ExecuteA64"].replace("z__DecodeA64(zghz3262506, zinstr)",
                                     "z__DecodeA32(zghz3262506, zinstr)")
    bad = dict(programs[1],ExecuteA64=lower("ExecuteA64",altered,True)[0])
    negative=module([programs[0],bad])[0]
    require(negative != lean,"inactive Lean negative control")
    (out/"TopWrappers.lean").write_text(lean)
    for filename in ("TopControl.lean","TopPaths.lean","top_control.py","decode_syntax.py",
                     "top_reader.py","top_lower.py","top_native.py","top_probe.h",
                     "TopRepair.lean","top_correction.py","top_depth.json","TopDepth.lean"):
        shutil.copyfile(HERE/filename,out/filename)
    write_json(out/"trees.json",dag)
    write_json(out/"bindings.json",signatures)
    write_json(out/"spans.json",stats)
    write_json(out/"controls.json",edits)
    report={"sources":SOURCES,"model":MODEL,"wrappers":len(PROCS),"signatures":len(signatures),
            "nodes":len(dag["nodes"]),"controls":len(edits),"predicates":PREDICATES,
            "scope":["unmatched instruction exception","T16 sequential advance",
                     "nonthrowing helper contracts","open callback semantics"],
            "instructions":{kind:{key:sum(row[kind][key] for row in stats.values())
                                  for key in ("visited","instructions")} for kind in ("sail","c")}}
    extra=[]
    negatives=[("wrong A64 callee",negative)]
    if args.corrected or args.native_runtime:
        model=checked(args.model,MODEL)
        spans=c_index(model)
    if args.corrected:
        import top_correction
        model,patch=top_correction.emission(model,spans["z__InstructionExecute"])
        spans=c_index(model)
        (out/"correction.patch").write_text(patch)
        report["corrected"],rollbacks=top_correction.validate(
            model,spans,c,programs[0],PROCS,lower,Trees,out,write_json)
        negatives.extend(rollbacks)
    if args.native_runtime or args.native_trace:
        import top_native
        if args.native_runtime:
            require(args.gmp and args.clang,"native probe requires --gmp and --clang")
            with tempfile.TemporaryDirectory(prefix="makoto-top-probe.") as work:
                report["native"]=top_native.run(model,spans,signatures,args.native_runtime,
                                                args.gmp,args.clang.resolve(),Path(work),out,
                                                args.corrected)
                del model
        else:
            data=args.native_trace.read_bytes()
            (out/"native.txt").write_bytes(data)
            report["native"]={"trace":digest(data),"mode":"read supplied observations only"}
        trace=(out/"native.txt").read_text()
        text,extra=top_native.witnesses(trace,args.corrected)
        (out/"TopProbe.lean").write_text(text)
        negatives.append(("changed native SError payload",top_native.wrong_payload(text)))
        report["native"]["observations"]=len(extra)
        report["native"]["events"]=len(re.findall("^event ",trace,re.M))
        report["native"]["attempts"]=len(re.findall("^attempt ",trace,re.M))
    report["proof"]=kernel(args.lean_bin,out,negatives,extra,args.corrected)
    report["files"]={p.name:digest(p.read_bytes()) for p in sorted(out.iterdir()) if p.is_file()}
    write_json(out/"report.json",report)
    print(f"{len(PROCS)} wrappers, {len(signatures)} C signatures, {len(edits)} source/C controls, "
          f"{len(extra)} native observations, {len(report['proof']['axioms'])} proof checks")


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--arm",required=True,type=Path,help="Arm v9.4-A tree with src/")
    parser.add_argument("--model",required=True,type=Path,help="fresh uncompressed armv9.c")
    parser.add_argument("--lean-bin",required=True,type=Path,help="directory with lean and leanchecker")
    parser.add_argument("--output",required=True,type=Path,help="new evidence directory")
    parser.add_argument("--corrected",action="store_true",
                        help="also prove and probe a separate two-edit private copy")
    mode=parser.add_mutually_exclusive_group()
    mode.add_argument("--native-runtime",type=Path,help="Sail runtime lib/ for fresh scripted probe")
    mode.add_argument("--native-trace",type=Path,help="only recheck recorded script observations")
    parser.add_argument("--gmp",type=Path,help="prefix with include/ and lib/")
    parser.add_argument("--clang",type=Path,help="host C compiler")
    compile_packet(parser.parse_args())


if __name__ == "__main__":
    main()

