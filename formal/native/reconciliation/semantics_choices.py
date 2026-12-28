"""Two globally accepted LDPOVERLAP resolutions, from raw dispatch to reset trials."""
import argparse
import difflib
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

import dispatch_audit
import dispatch_c
import dispatch_checks
import dispatch_proof
import dispatch_source
import execution_dimensions as dims
import integrated_build as build
import integrated_constraints as constraints
import integrated_memory_driver as driver
import integrated_policy as policy
import operand_proofs as proof

check,read,digest,serialized = policy.check,policy.read,proof.digest,proof.serialized
HERE = Path(__file__).resolve().parent
REPORT = "d9e4cc7710458a4a01323e5ce18d3c7640778ca3929d1b90116b6e4a9a48f942"
ALTERNATE = "566860e25a082a63d504ff05e12d2dddb3932f2d53c0bb547ec4f671885e94ad"
OBJECT = "8eb94902248ae54297cfbf5497856157cba8217d4046c59dd3eb72fa7fd80937"
KEY = "Unpredictable_LDPOVERLAP"
LINE = b"    case zUnpredictable_LDPOVERLAP: zcbz35791 = zConstraint_UNDEF; break;"
CONTROL = b"    case zUnpredictable_LDPOVERLAP: zcbz35791 = zConstraint_NOP; break;"
WORDS = [0x887f0441,0x887f8441,0xc87f0441,0xc87f8441,0xc87f0c41]
FALSE = [
    "switchOn key rules = 4",
    "switchOn key alternate = 2",
    "sites.all (checked []) = true",
    "short 0 [1,2,4] = true",
    "short 4 [1,2,4] = false",
    "opcode false true = 0xc87f0c41",
    "hit true false = hit false false",
    "undefinedAt false = taken",
    "undefinedAt true = undefinedAt false",
]
IMPORTS = """import SemanticsChoices
open NiuePay.SemanticsChoices NiuePay.IntegratedPolicy
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000"""

MAIN = br"""
static void snapshot(void) {
    struct zProcState p = zPSTATE;
    if (have_exception || !mpz_fits_ulong_p(zSEE)) exit(12);
    uint64_t row[] = {
        z_PC, z__ThisInstr, mpz_get_ui(zSEE), p.zEL, p.zSP, p.znRW,
        zESR_EL3.zbits, zELR_EL3, zSPSR_EL3.zbits, zFAR_EL3, REGS
    };
    for (unsigned i=0;i<sizeof row/sizeof *row;++i)
        if (printf("%llu%c",(unsigned long long)row[i],i+1==sizeof row/sizeof *row?'\n':' ')<0) exit(13);
}
int main(int argc,char **argv) {
    if (argc!=2) return 10;
    uint32_t word=strtoul(argv[1],NULL,16);
    model_init();
    if (z__InitSystem(UNIT)!=UNIT || have_exception) return 11;
    for (unsigned b=0;b<4;b++) write_mem(b,(word>>(8*b))&255);
    snapshot();
    if (zstep_model(UNIT)!=UNIT) return 14;
    snapshot();
    model_fini();
    return fflush(stdout)!=0;
}
"""

def harness(model):
    base = driver.source(model)
    check(base.count(b"static unsigned step;")==1,"ambiguous ABI")
    registers = b", ".join(f"zR{r}".encode() for r in range(31))
    return base.split(b"static unsigned step;")[0]+MAIN.replace(b"REGS",registers)

def samples():
    # The control loads a pair of 64-bit values at address zero.
    # Its first doubleword contains the instruction and four zero bytes.
    initial = [0,0,0,3,1,0,0,0,0,0]+[0]*31
    observations = {}
    for k in ("policy","alternate"):
        runs = {}
        for word in WORDS:
            overlap = (word & 31)==((word>>10)&31)
            trap = overlap and k=="policy"
            post = initial.copy()
            post[:3] = [0x200 if trap else 4,word,579 if (word>>15)&1 else 580]
            if trap:
                post[6:9] = [0x02000000,0,0x3cd]
            if not overlap:
                post[11] = word
            runs[f"{word:08x}"] = [initial,post]
        observations[k] = runs
    return observations

def native(folder,gmp,source,obj,runtime,expected):
    folder.mkdir()
    for name,data in runtime.items():
        (folder/name).write_bytes(data)
    (folder/"trial.c").write_bytes(source)
    (folder/"armv9.o").write_bytes(obj)
    subprocess.run(["/usr/bin/clang","-Wl,-reproducible","-O0","-DHAVE_SETCONFIG",
                    "-I",gmp/"include","trial.c",*build.SOURCES,"armv9.o",
                    "-L",gmp/"lib","-lgmp","-lz","-o","trial"],cwd=folder,check=True)
    exe = folder/"trial"
    for word,pair in expected.items():
        expected_raw = "".join(" ".join(str(n) for n in row)+"\n" for row in pair).encode()
        cp = subprocess.run([exe,word],cwd=folder,capture_output=True,check=True,timeout=30)
        check(not cp.stderr and cp.stdout==expected_raw,
              f"unexpected post-state {word}: {cp.stdout!r} {cp.stderr!r}")
    return digest(exe.read_bytes())

def trials(root,build_path,gmp,model,variant,runtime,source,cases):
    parent_obj = policy.verify_folder(build_path,model,runtime)
    alt = root/"variant"
    alt.mkdir()
    (alt/"armv9.c").write_bytes(variant)
    for name,data in runtime.items():
        if name.endswith(".h"):
            (alt/name).write_bytes(data)
    subprocess.run(["/usr/bin/clang","-I",gmp/"include","-DHAVE_SETCONFIG","-O0",
                    "-w","-Dmain=armv9main","-c","armv9.c"],cwd=alt,check=True)
    other_obj = read(alt/"armv9.o",128<<20,OBJECT)
    return {k:native(root/k,gmp,source,obj,runtime,cases[k]) for k,obj in
            [("policy",parent_obj),("alternate",other_obj)]}


def inputs(packet,arm,integrated):
    model,runtime,_,rules = policy.inputs(packet,arm)
    check(rules.get(KEY)=="Constraint_UNDEF" and model.count(LINE)==1 and CONTROL not in model,
          "wrong original policy")
    variant = model.replace(LINE,CONTROL)
    check(digest(variant)==ALTERNATE and variant.replace(CONTROL,LINE)==model,"policy edit drift")
    _,rows = dims.pinned(integrated/"constraints",constraints.REPORT)
    _,inner = dims.pinned(integrated/"lookup",proof.STAGES["policy"]["report"])
    keys,values,guards = [json.loads(rows[k+".json"]) for k in ("keys","values","guards")]
    check(keys[3]==KEY and [values[i] for i in (1,2,4)]==
          ["Constraint_UNKNOWN","Constraint_UNDEF","Constraint_NOP"],"wrong enum labels")
    seen = [(file,line,name) for file,line,name,k,src,gen in guards
            if k==KEY and src==gen==["Constraint_UNKNOWN","Constraint_UNDEF","Constraint_NOP"]]
    check(len(seen)==sum(row[3]==KEY for row in guards)==37,"wrong key coverage")
    source = dispatch_source.read(packet/"inputs/new/arm-v9.4-a")
    gen = dispatch_c.read(model)
    dispatch_checks.compare(source,gen)
    check(gen==dispatch_c.read(variant),"unexpected dispatch edit")
    names = re.findall(r'⟨"(zdecode_\w+)","zexecute_',inner["InnerJoinRows.lean"].decode())
    for mnemonic,idx,line,tag in [("ldaxp",3359,29042,579),("ldxp",3448,29128,580)]:
        name="zdecode_"+mnemonic+"_aarch64_instrs_memory_exclusive_pair"
        check(names[idx]==name and ("src/instrs64.sail",line,name) in seen and
              [r.tag for r in source[0]["A64_LoadStore"] if r.target==name]==[tag],
              "argument or decoder changed")
        text = inner["PathRows.lean"].decode()
        block = text.split(f"def chunk{idx//32*32} : List Code := [")
        check(len(block)==2 and f"src/instrs64.sail:{line}." in block[1].splitlines()[1+idx%32],
              "wrong path position")
    all_files = {k[:-5]:v.decode() for data in (rows,inner)
                 for k,v in data.items() if k.endswith(".lean")}
    all_files.update(dispatch_proof.modules(source,gen))
    for k in ("Dispatch","SailFields","SemanticsChoices"):
        all_files[k] = (HERE/(k+".lean")).read_text()
    files = {}
    def add(k):
        if k in files or k in ("Init","Std"):
            return
        files[k] = all_files[k]
        for dep in re.findall(r"^import (\w+)$",files[k],re.M):
            add(dep)
    add("SemanticsChoices")
    check(len(files)==80,"proof closure changed")
    patch = "".join(difflib.unified_diff([LINE.decode()+"\n"],[CONTROL.decode()+"\n"],
                    fromfile="a/armv9.c",tofile="b/armv9.c"))
    lineno = model.count(b"\n",0,model.index(LINE))+1
    patch = patch.replace("@@ -1 +1 @@",f"@@ -{lineno} +{lineno} @@").encode()
    driver_code = harness(model)
    check(driver_code==harness(variant),"driver ABI differs")
    artifacts = {"choices.patch":patch,"trial.c":driver_code,
                 "observations.json":serialized(samples()),
                 "SemanticsChoices.lean":files["SemanticsChoices"].encode()}
    report = dict(key=KEY,uses=seen,policy=policy.MODEL,alternate=ALTERNATE,
                  policy_object=policy.OBJECT,alternate_object=OBJECT,
                  runtime=build.RUNTIME,inner=proof.STAGES["policy"]["report"],constraints=constraints.REPORT,
                  modules={k:digest(v.encode()) for k,v in files.items()},negative=FALSE)
    return files,artifacts,report,model,variant,runtime

def result(files,artifacts,report,logs,executables):
    record = dict(report,audited=proof.validate(files,logs),logs=logs,executables=executables,
                  artifacts={k:digest(v) for k,v in artifacts.items()})
    return artifacts | {"report.json":serialized(record)}

def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("packet","arm","integrated","policy-build","lean-bin","gmp"):
        p.add_argument("--"+name,type=Path,required=name in ("packet","arm","integrated"))
    p.add_argument("--jobs",type=int,choices=range(1,6),default=3)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--archive",type=Path)
    mode.add_argument("--out",type=Path)
    a = p.parse_args()
    check(all(bool(v)==bool(a.out) for v in (a.lean_bin,a.policy_build,a.gmp)),
          "use --policy-build, --gmp and --lean-bin only for a fresh run")
    files,artifacts,report,model,variant,runtime = inputs(a.packet,a.arm,a.integrated)
    if a.archive:
        receipt = json.loads(read(a.archive/"report.json",1<<20,REPORT))
        logs,executables = receipt["logs"],receipt["executables"]
    else:
        with TemporaryDirectory() as tmp:
            root,lean = Path(tmp).resolve(),a.lean_bin.resolve()
            logs = dispatch_audit.replay(files,root/"proof",lean,a.jobs)
            proof.reject(root/"proof",lean,IMPORTS,FALSE)
            executables = trials(root,a.policy_build,a.gmp.resolve(),model,variant,runtime,
                                 artifacts["trial.c"],samples())
    data = result(files,artifacts,report,logs,executables)
    check(digest(data["report.json"])==REPORT,"different result")
    if a.archive:
        check({x.name for x in a.archive.iterdir()}==data.keys(),"archive inventory")
        for name,raw in data.items():
            check(read(a.archive/name,1<<20)==raw,"changed "+name)
        print("Authenticated policy choice proof and 10 reset trials. No Lean or native execution.")
    else:
        a.out.mkdir(parents=True,exist_ok=False)
        for name,raw in data.items():
            (a.out/name).write_bytes(raw)
        print("Replayed 80 modules, 9 controls and 10 reset trials.")

if __name__ == "__main__":
    main()
