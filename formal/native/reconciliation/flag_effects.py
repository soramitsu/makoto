"""A64 AXFLAG, CFINV and XAFLAG from selector through the NZCV write."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

import barrier_effects as barrier

boot, gen, edges = barrier.boot, barrier.gen, barrier.edges
check, read, digest = barrier.check, barrier.read, barrier.digest
HERE = Path(__file__).resolve().parent
PIN = "e38cacb6a5dc07524a86ddc904c3e550beae9e00e820037c74703c5a3a43e168"
OPS = (("axflag",66,0xd500405f,"Format","FlagM2",2603),
       ("cfinv",123,0xd500401f,"Manipulate","FlagM",6786),
       ("xaflag",1030,0xd500403f,"Format","FlagM2",52901))


def execute(body, symbol):
    """Symbolically execute straight-line fixed-width assignments in C order."""
    from top_reader import ControlReader
    text = re.sub(r"\(~\((\w+)\) & UINT64_C\(0b1\)\)", r"flagNot(\1)",body.decode())
    check("flagNot" not in body.decode(),"reserved name")
    rd = ControlReader(text,True)
    ty, key, params = rd.c_head()
    check(ty == "unit" and key == symbol and len(params) == 1 and params[0][0] == "unit", "flag ABI")
    code = rd.block()
    check(rd.peek() == "<end>" and code[-4][0] == code[-2][0] == "label"
          and code[-3][0] == "return" and code[-1] == ("return",("var","UNIT")), "wrong return")
    regs = ["zPSTATE.z"+b for b in "NZCV"]
    env = {v:(b.lower(),"uint64_t") for v,b in zip(regs,"NZCV")}
    env["UNIT"] = ("()","unit")
    types = {k:t for k,(_,t) in env.items()}
    writes = []

    def val(x):
        if x[0] == "var":
            check(x[1] in env,"uninitialized operand")
            return env[x[1]]
        if x == ("call","UINT64_C",(("lit","0b0"),)):
            return "(0 : BitVec 64)","uint64_t"
        if x[0] in ("|","&"):
            a,b = bits(x[1]),bits(x[2])
            return f"({a} {x[0]*3} {b})","uint64_t"
        if x[:2] == ("call","flagNot"):
            (inner,) = x[2]
            return f"((~~~{bits(inner)}) &&& 1)","uint64_t"
        raise ValueError("unsupported operation "+str(x))

    def bits(x):
        value,ty = val(x)
        check(ty == "uint64_t","flag width")
        return value

    for op in code[:-4]:
        if op[0] == "declare":
            check(op[1] not in types and op[2] in ("unit","uint64_t"), "local flag declaration")
            types[op[1]] = op[2]
        else:
            check(op[0] == "assign" and op[1] != "UNIT", "nonlinear flag body")
            v = op[1]
            env[v] = val(op[2])
            check(env[v][1] == types[v],"changed flag type")
            if v in regs:
                writes.append(v)
    check(val(code[-3][1]) == ("()","unit") and
          writes == ([regs[2]] if symbol.endswith("cfinv") else regs),"unexpected stores")
    return [env[r][0] for r in regs]


SAIL = {
    "axflag": ("0b0","PSTATE.Z | PSTATE.V","PSTATE.C & not_vec(PSTATE.V)","0b0"),
    "xaflag": ("not_vec(PSTATE.C) & not_vec(PSTATE.Z)","PSTATE.Z & PSTATE.C",
               "PSTATE.C | PSTATE.Z","not_vec(PSTATE.C) & PSTATE.Z"),
    "cfinv": ("PSTATE.N","PSTATE.Z","not_vec(PSTATE.C)","PSTATE.V"),
}


def first(fn, text):
    h = re.search(r"^function "+fn+r" [^=\n]+ = \{\n.*?^}",text,re.S|re.M)
    check(h,"missing Sail function")
    return h[0]


def guard(dec, fn, feature, line):
    return f"""unit {dec}(uint64_t zCRm) {{
        __label__ end_function_1, end_block_exception_2;
        unit zcbz31;
        {{ bool zgaz31; {{ bool zgaz32;
           zgaz32=zHaveFlag{feature}Ext(UNIT); zgaz31=not(zgaz32); }}
           unit zgsz31; if (zgaz31) {{
             struct zexception zgaz33;
             CREATE(zexception)(&zgaz33); zError_Undefined(&zgaz33,UNIT);
             COPY(zexception)(current_exception,zgaz33); have_exception=true;
             COPY(sail_string)(throw_location,"src/instrs64.sail:{line}.8-{line}.32");
             KILL(zexception)(&zgaz33); goto end_block_exception_2;
             KILL(zexception)(&zgaz33);
           }} else {{ zgsz31=UNIT; }}
        }}
        zcbz31={fn}(UNIT);
        end_function_1:; return zcbz31;
        end_block_exception_2:; return UNIT;
    }}""".encode()


def accessor(which,tag):
    return f"""bool zHaveFlag{which}Ext(unit zgsz31) {{
        __label__ cleanup_1,end_cleanup_2,end_function_3,end_block_exception_4;
        bool zcbz31; zcbz31=zIsFeatureImplemented(zFEAT_{tag});
        goto cleanup_1; goto end_cleanup_2;
        cleanup_1:; goto end_function_3; end_cleanup_2:; end_function_3:;
        return zcbz31; end_block_exception_4:; return false;
    }}""".encode()


def source(text,k,fn,dec,which,tag):
    if k == "cfinv":
        body = "PSTATE.C = not_vec(PSTATE.C)"
    else:
        body = ";\n    ".join([f"let {b} : bits(1) = {v}" for b,v in zip("nzcv",SAIL[k])] +
                              [f"PSTATE.{b} = {b.lower()}" for b in "NZCV"])
    check(first(fn,text) == f"function {fn} () = {{\n    {body}\n}}","Sail flag equations")
    check(first(dec,text) == f"""function {dec} CRm = {{
    if not_bool(HaveFlag{which}Ext()) then {{
        throw(Error_Undefined())
    }};
    {fn}()
}}""", "Sail flag decoder")
    check(first("HaveFlag"+which+"Ext",text) == f"""function HaveFlag{which}Ext () = {{
    return(IsFeatureImplemented(FEAT_{tag}))
}}""","feature selection")
    def boolean(t):
        t = re.sub(r"PSTATE\.([NZCV])",lambda m:m[1].lower(),t)
        return re.sub(r"not_vec\((.)\)",r"(!\1)",t).replace("0b0","false").replace(
            " | "," || ").replace(" & "," && ")
    return [boolean(v) for v in SAIL[k]]


def definition(model,name):
    token = b" "+name.encode()+b"("
    start = 0
    while True:
        i = model.index(token,start)
        start = model.index(b"\n",i)
        if model[start:start+3] == b"\n{\n":
            return model[model.rindex(b"\n",0,i)+1:model.index(b"\n}\n",start)+2]
        start += 1


MSR = "zdecode_msr_imm_aarch64_instrs_system_register_cpsr"


def msr(text,model):
    head = f"function {MSR[1:]} (op2, CRm, op1) = {{\n"
    prefix = f"""unit {MSR}(uint64_t zop2,uint64_t zCRm,uint64_t zop1) {{
       __label__ end_function_1,end_block_exception_2; unit zcbz31;"""
    for i,alias in enumerate(("CFINV","XAFLAG","AXFLAG")):
        head += f"""    if op1 == 0b000 & op2 == 0b{i:03b} then {{
        throw(Error_See("{alias}"))
    }};
"""
        n = 39061+3*i
        a,b,e = [f"zgaz3{3*i+j}" for j in range(3)]
        x,y = [f"zgsz3{2*i+j}" for j in range(2)]
        prefix += f"""{{
          bool {a}; {{
            bool {b}; {b}=(zop1==UINT64_C(0b000)); bool {x};
            if({b}) {{ {x}=(zop2==UINT64_C(0b{i:03b})); }} else {{ {x}=false; }}
            {a}={x};
          }}
          unit {y};
          if({a}) {{
            struct zexception {e}; CREATE(zexception)(&{e}); zError_See(&{e},"{alias}");
            COPY(zexception)(current_exception,{e}); have_exception=true;
            COPY(sail_string)(throw_location,"src/instrs64.sail:{n}.8-{n}.{33 if i==0 else 34}");
            KILL(zexception)(&{e}); goto end_block_exception_2; KILL(zexception)(&{e});
          }} else {{ {y}=UNIT; }}
        }}"""
    check(text.count(head) == 1,"changed alias order")
    raw = definition(model,MSR)
    end = raw.rindex(b"\nend_block_exception_")
    chunk = raw[:raw.index(b"\n  {\n    unit ",raw.index(b'"AXFLAG"'))] + raw[end:]
    edges.census.correspond((prefix+"end_block_exception_2:; return UNIT; }").encode(),chunk)
    return digest(chunk)


def code(packet,model):
    root = packet/"inputs/new/arm-v9.4-a"
    text = "\n".join(read(root/k,12<<20,h).decode() for k,h in gen.pin.arm(root,"new")[0]["inputs"])
    lines = ["import FlagRetry","namespace NiuePay.FlagWrite",
             "set_option linter.unusedVariables false","set_option maxHeartbeats 5000000",
             "set_option maxRecDepth 65536",
             "abbrev Quad (α : Type) := α × α × α × α",
             "def pack (b : Bool) := BitVec.ofNat 64 b.toNat",
             "def lift (q : Quad Bool) : Quad (BitVec 64) :=",
             "  (pack q.1, pack q.2.1, pack q.2.2.1, pack q.2.2.2)", ""]
    bodies = {MSR:msr(text,model)}
    for k,site,word,which,feature,line in OPS:
        name = "aarch64_instrs_integer_flags_"+k
        fn,dec = "execute_"+name, "decode_"+k+"_"+name
        sail = source(text,k,fn,dec,which,feature)
        def get(key):
            body = definition(model,key)
            bodies[key] = digest(body)
            return body
        edges.census.correspond(guard("z"+dec,"z"+fn,which,line),get("z"+dec))
        edges.census.correspond(accessor(which,feature),get("zHaveFlag"+which+"Ext"))
        target = execute(get("z"+fn),"z"+fn)
        flag = "m2" if feature == "FlagM2" else "m"
        previous = f'(703,"{MSR}",[1,0,0]),' if k == "xaflag" else ""
        result = f'some ({site},[{previous}({site},"z{dec}",[0])])'
        lines.extend([f"def sail_{k} (n z c v : Bool) : Quad Bool := ({', '.join(sail)})",
           f"def c_{k} (n z c v : BitVec 64) : Quad (BitVec 64) := ({', '.join(target)})",
           f"theorem value_{k} (n z c v : Bool) :",
           f"    c_{k} (pack n) (pack z) (pack c) (pack v) = lift (sail_{k} n z c v) := by",
           "  cases n <;> cases z <;> cases c <;> cases v <;> rfl",
           f"#print axioms value_{k}",
           f"theorem select_{k} (emit : Bool) : path emit {word} =",
           f"    {result} := by cases emit <;> rfl",
           f"#print axioms select_{k}",
           f"def outcome_{k} (emit m m2 n z c v : Bool) : Option (Bool × Quad (BitVec 64)) := do",
           f"  let {result} := path emit {word} | none",
           f"  if emit then return (if !{flag} then (true, lift (n,z,c,v)) else",
           f"    (false, c_{k} (pack n) (pack z) (pack c) (pack v)))",
           f"  else return (if {flag} then (false, lift (sail_{k} n z c v)) else",
           "    (true, lift (n,z,c,v)))",
           f"theorem whole_{k} (emit m m2 n z c v : Bool) :",
           f"    outcome_{k} emit m m2 n z c v = some (if {flag} then",
           f"      (false, lift (sail_{k} n z c v)) else (true, lift (n,z,c,v))) := by",
           f"  unfold outcome_{k}",f"  rw [select_{k},value_{k}]",
           f"  cases emit <;> cases {flag} <;> rfl", f"#print axioms whole_{k}", ""])
        needle, substitute = ((b" = zPSTATE.zC;",b" = zPSTATE.zZ;") if k == "cfinv" else
                              (b" | ",b" & "))
        old = get("z"+fn)
        check(old.count(needle) == 1, "bad control")
        altered = execute(old.replace(needle,substitute),"z"+fn)
        flags = "false true false false"
        lines.extend([f"def edited_{k} (n z c v : BitVec 64) : Quad (BitVec 64) := ({', '.join(altered)})",
            f"example : edited_{k} 0 1 0 0 ≠ lift (sail_{k} {flags}) := by decide", ""])
    _,site,word,*_ = next(row for row in OPS if row[0] == "xaflag")
    dec = "decode_xaflag_aarch64_instrs_integer_flags_xaflag"
    lines.extend([f"example : path true {word} ≠",
                  f'    some ({site},[({site},"z{dec}",[0])]) := by',
                  "  rw [select_xaflag]; decide", ""])
    return "\n".join(lines+["end NiuePay.FlagWrite",""]), bodies


def driver():
    return boot.driver().split("int main(",1)[0]+r"""
int main(int argc, char **argv) {
    if (argc != 3) return 1;
    const uint32_t word = (uint32_t)strtoul(argv[1], NULL, 10);
    const unsigned flags = (unsigned)strtoul(argv[2], NULL, 10);
    if (flags >= 16) return 2;
    model_init();
    z__InitSystem(UNIT);
    store(0,0xd2800001,4);
    store(4,0xf2a00001 | (flags << 17),4);
    store(8,0xd51b4201,4);
    store(12,word,4);
    for (int i=0;i<3;i++) {
        zstep_model(UNIT);
        if (have_exception) return 3;
    }
    observe();
    zstep_model(UNIT);
    observe();
    if (have_exception) return 4;
    model_fini();
    return 0;
}
"""


def run(packet,model,obj,gmp,clang):
    check(gen.file_sha(obj) == barrier.OBJECTS[0], "different Arm object")
    with TemporaryDirectory() as tmp:
        work = Path(tmp).resolve()
        abi = boot.reset.abi(model)
        (work/"thumb_abi.h").write_text(abi)
        (work/"flags.c").write_text(driver())
        gen.stage_library(packet/"inputs/releases/sail-0.19.tbz",work/"lib")
        for name,pin in boot.reset.NEW_RUNTIME.items():
            (work/name).write_bytes(boot.reset.checked(work/"lib"/name,pin))
        tool = work/"flags"
        subprocess.run([clang,"-Wl,-reproducible","-O0","-DHAVE_SETCONFIG","-I",gmp/"include","flags.c","elf.c",
                        "rts.c","sail.c","sail_failure.c","sail_config.c","cJSON.c",obj.resolve(),
                        "-L",gmp/"lib","-lgmp","-lz","-o",tool],cwd=work,check=True)
        data = {}
        for name,_,word,*_ in OPS:
            data[name] = []
            for flags in range(16):
                p = subprocess.run([tool,str(word),str(flags)],cwd=work,capture_output=True,
                                   timeout=120,check=True)
                check(not p.stderr,"unexpected diagnostic")
                pair = [list(map(int,line.split())) for line in p.stdout.splitlines()]
                data[name].append(pair)
            print(name,len(data[name]),"boot trials",flush=True)
        return dict(program=gen.file_sha(tool),rows=data)


def inspect(native):
    fields = boot.reset.FIELDS.copy()
    fields.insert(fields.index("PAN"),"C")
    rows = native["rows"]
    check(set(rows) == set(SAIL) and re.fullmatch("[0-9a-f]{64}",native["program"]), "wrong native archive")
    for k,tag,word,*_ in OPS:
        check(len(rows[k]) == 16,"missing flags")
        for i,(before,after) in enumerate(rows[k]):
            p,q = [dict(zip(fields,x,strict=True)) for x in (before,after)]
            n,z,c,v = (i>>j & 1 for j in (3,2,1,0))
            check(p["pc"] == 12 and p["enc"] == 0 and p["EL"] == 3 and p["cond"] == 14
                  and p["opcode"] == 0xd51b4201 and p["exception"] == 0 and p["see"] == 702
                  and (p["N"],p["Z"],p["C"],p["V"]) == (n,z,c,v),"wrong MSR result")
            expect = {"axflag":(0,z|v,c&(1-v),0), "cfinv":(n,z,1-c,v),
                      "xaflag":((1-c)&(1-z),z&c,c|z,(1-c)&z)}[k]
            check(q == dict(p, pc=16,opcode=word,see=tag,**dict(zip("NZCV",expect))),
                  "wrong flag result "+k)


def parents(packet, arm):
    files, logs, info = barrier.retry.inputs(packet,arm)
    retry = json.loads(read(arm/"compiler/retry/report.json",1<<20,barrier.retry.PIN))
    barrier.retry.validate(files["RetryCases"], retry["log"])
    check(retry == dict(**info,log=retry["log"]), "changed retry evidence")
    logs = logs | {"DecodeRetry":"","RetryCases":retry["log"]}
    check(len(files) == 89 and files.keys() == logs.keys(), "wrong parent set")
    return files, logs


def build(lean, checked, parent, prior, modules):
    with TemporaryDirectory() as tmp:
        work = Path(tmp).resolve()/"proof"
        if not checked:
            logs = edges.audit.replay(parent | modules,work,lean,2)
            for k,s in prior.items():
                check(logs.pop(k) == s,"changed import "+k)
            return logs
        # Reuse only the local objects from a preceding trusted proof build.
        work.mkdir()
        for k,s in parent.items():
            check((checked/(k+".lean")).read_bytes() == s.encode(), "different parent "+k)
            obj = checked.resolve()/(k+".olean")
            check(obj.is_file(), "missing parent "+k)
            (work/obj.name).symlink_to(obj)
        env = dict(os.environ, LEAN_PATH=str(work), LEAN_NUM_THREADS="1")
        def call(cmd):
            return subprocess.check_output(cmd,env=env,cwd=work,text=True)
        check(call([lean/"lean","--version"]).startswith("Lean (version 4.30.0,"), "need Lean 4.30.0")
        logs = {}
        for k,s in modules.items():
            (work/(k+".lean")).write_text(s)
            logs[k] = call([lean/"lean","-j1","-s131072","-DwarningAsError=true",
                            "-o",k+".olean",k+".lean"])
            call([lean/"leanchecker",k])
        return logs


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--packet",type=Path,required=True)
    p.add_argument("--arm",type=Path,required=True)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--archive",type=Path)
    mode.add_argument("--out",type=Path)
    p.add_argument("--lean-bin",type=Path)
    p.add_argument("--object",type=Path)
    p.add_argument("--gmp",type=Path)
    p.add_argument("--clang",type=Path,default=Path("/usr/bin/clang"))
    p.add_argument("--checked",type=Path,help="trust the local parent objects of a completed build")
    a = p.parse_args()
    parent, prior = parents(a.packet,a.arm)
    model = read(a.arm/"compiler/fixed/arm-v9.4-a/c/armv9.c",512<<20,barrier.MODELS[0])
    generated,bodies = code(a.packet,model)
    modules = dict(FlagRetry=(HERE/"FlagRetry.lean").read_text(), FlagWrite=generated)
    if a.archive:
        check(not any((a.checked,a.lean_bin,a.object,a.gmp)),"unexpected build inputs")
        report = json.loads(read(a.archive/"report.json",1<<20,PIN))
        for k,s in modules.items():
            check(read(a.archive/(k+".lean"),1<<20) == s.encode(), "changed module "+k)
        logs,native = report["logs"], report["native"]
    else:
        check(a.lean_bin and a.object and a.gmp, "supply --lean-bin --object --gmp")
        logs = build(a.lean_bin.resolve(),a.checked,parent,prior,modules)
        native = run(a.packet,model,a.object,a.gmp.resolve(),a.clang.resolve())
    inspect(native)
    count = edges.audit.verified(modules,logs)
    check(count == 9 and len(bodies) == 9,"wrong flag scope")
    result = dict(parent=barrier.retry.PIN,model=barrier.MODELS[0],object=barrier.OBJECTS[0],
                  driver=digest(driver().encode()),header=digest(boot.reset.abi(model).encode()),
                  definitions=bodies,modules={k:digest(s.encode()) for k,s in modules.items()},
                  logs=logs,conclusions=count,native=native)
    if a.archive:
        check(report == result, "different flag evidence")
        print("Matched three A64 flag words, nine proof checks and 48 reset trials offline.")
    else:
        a.out.mkdir()
        for k,s in modules.items():
            (a.out/(k+".lean")).write_text(s)
        gen.write(a.out/"report.json",result)
        print(count,gen.file_sha(a.out/"report.json"))


if __name__ == "__main__":
    main()
