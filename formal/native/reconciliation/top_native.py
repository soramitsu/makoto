"""Exercise all original wrapper bodies in a fresh model with scripted leaves."""
from hashlib import sha256
import json
from pathlib import Path
import subprocess

from decode_syntax import require
from top_lower import ABI, FIELDS, PROCS
from top_reader import ControlReader

HERE = Path(__file__).resolve().parent
NEW_RUNTIME = {
    "cJSON.c": "b948c32c8f08d795e4f95407f58995a2b4cce883c455c4a467b38b83e6c3d79d",
    "cJSON.h": "fda63720ffad1d007802f62204831018d167084c26e2ce08ad36f11529a90682",
    "sail_config.c": "fd0c2bcd988f94a323899813a651a280f0b960d9a634e4cc38d7fed28fa6bc17",
    "sail_config.h": "785fcaedea02c71cda98d00b228cdba937b7ced104169ba32cc22f2a95a99197",
    "elf.c": "a668ebf5d39e07ab2d7ac1db6d53b532cdf7ff6965bf80fe6ec8d3ca9c390bd2",
    "elf.h": "b9fa7bbb0320f020caf9dfb3120a1ef7f77af1398dc10f67cf2ce9379d7b982d",
    "rts.c": "e7a88067489aa4f98ef023ae2700f01222d2b8a2cd15f2943b732272fb88b47a",
    "rts.h": "d04b6923628ebf4f7667ede697434411b2de0b766b23ab3dca5936fed3608bd7",
    "sail.c": "d5770a018f6fe7b4dae2eea68c1bbd807b1f3176009d91df33adc9f442bacb52",
    "sail.h": "59fe021abb80ec89b166001569e13f00fee5d5db0619f028ce946b5520144b46",
    "sail_failure.c": "65550d3c8037a09cdfe06a813159465076512582605627c69b269fdcb57e86cf",
    "sail_failure.h": "6efe77b0649475421578068a22b40807af896281233e12a0a02c9061b3bdaaf4",
}


def stub(name,signature):
    result,symbol,args = ControlReader(signature,True).c_head()
    require(symbol=="z"+name, "callback symbol")
    head = "static " + signature.replace(symbol+"(", "controller_"+name+"(")
    values = [arg for ty,arg in args if ty!="unit"]
    code = []
    out = "UNIT"
    if name=="TakePendingInterrupts":
        values = [values[0]+".z"+f for f in FIELDS]
        code.append("interrupt_probe();")
        out = "false"
    elif name.startswith("__Decode"):
        values[0] = "mpz_get_ui("+values[0]+")"
        if name=="__DecodeA64":
            code.append("dispatch_probe();")
    elif name=="AArch64_UndefinedFault":
        code += ["zError_ExceptionTaken(current_exception, UNIT);","have_exception = true;"]
    elif name=="UsingAArch32":
        out = "zPSTATE.znRW"
    elif name in ("Halted","AArch64_ExecutingERETInstr"):
        out = "false"
    elif name=="EDSCR_read":
        out = "(struct zEDSCR_Type){0}"
    elif name=="EDSCR_write":
        values[0] += ".zbits"
    elif name=="ThisInstrAddr":
        ptr,width = values
        values = ["mpz_get_ui("+width+")"]
        code.append("CONVERT_OF(lbits, fbits)("+ptr+", z_PC, mpz_get_ui("+width+"), true);")
    elif name=="CreateAccDescIFetch":
        out = "(struct zAccessDescriptor){.zel=1, .zread=true, .zfirst=true}"
    elif name.endswith("_MemSingle_read"):
        ptr,addr,n,d,aligned = values
        values = [addr,n,f"({d}.zel==1 && {d}.zread && {d}.zfirst ? 73 : 0)",aligned]
        code.append("CONVERT_OF(lbits, fbits)("+ptr+", opcode, 8*"+n+", true);")
    else:
        require(result=="unit", "unscripted result "+name)
    arguments = "(uint64_t[]){"+", ".join(values)+"}" if values else "NULL"
    code.insert(0, f'event("{name}", {len(values)}, {arguments});')
    if result!="void":
        code.append("return "+out+";")
    return head+";",head+" {\n  "+"\n  ".join(code)+"\n}\n"


def render(model,spans,signatures,dest,repaired=False):
    helpers = sorted(set(ABI)-set(PROCS))
    declarations,functions = zip(*(stub(k,signatures[k]) for k in helpers))
    start = ("\n"+"\n".join(declarations)+"\n").encode()
    defines = ("\n"+"\n".join(f"#define z{k} controller_{k}" for k in helpers)+"\n").encode()
    undefs = ("\n"+"\n".join(f"#undef z{k}" for k in helpers)+"\n").encode()
    end = 0
    with dest.open("wb") as f:
        f.write(b"#define main original_model_main\n")
        for name in sorted(PROCS,key=lambda k:spans["z"+k].start):
            span = spans["z"+name]
            f.write(memoryview(model)[end:span.start])
            if end==0:
                f.write(start)
            f.write(defines)
            f.write(model[span])
            f.write(undefs)
            end = span.stop
        f.write(memoryview(model)[end:])
        if repaired:
            f.write(b"\n#define TOP_REPAIRED\n")
        f.write(b'\n#include "top_probe.h"\n')
        f.write("\n".join(functions).encode())
    return {"declarations":declarations,"functions":functions,"defines":defines.decode(),
            "undefs":undefs.decode()}


def run(model,spans,signatures,runtime,gmp,clang,work,evidence,repaired=False):
    for filename,digest in NEW_RUNTIME.items():
        data = (runtime/filename).read_bytes()
        require(sha256(data).hexdigest()==digest, "wrong runtime "+filename)
        (work/filename).write_bytes(data)
    (work/"top_probe.h").write_bytes((HERE/"top_probe.h").read_bytes())
    src = work/"top_model.c"
    patches = render(model,spans,signatures,src,repaired)
    (evidence/"instrumentation.json").write_text(json.dumps(patches,indent=2)+"\n")
    options = [str(clang),"-O0","-w","-DHAVE_SETCONFIG","-I",str(gmp.resolve()/"include")]
    invoke = options+["-o","probe","top_model.c","elf.c","rts.c","sail.c","sail_failure.c",
                      "sail_config.c","cJSON.c","-L",str(gmp.resolve()/"lib"),"-lgmp","-lz"]
    subprocess.run(invoke,cwd=work,check=True)
    data = subprocess.run([str(work/"probe")],cwd=work,check=True,capture_output=True)
    require(not data.stderr, "unexpected runtime diagnostic "+repr(data.stderr[:200]))
    (evidence/"native.txt").write_bytes(data.stdout)
    return {"callbacks":len(patches["declarations"]),"runtime":NEW_RUNTIME,
            "model_with_callbacks":sha256(src.read_bytes()).hexdigest(),
            "trace":sha256(data.stdout).hexdigest(),
            "compiler":subprocess.check_output([str(clang),"--version"],text=True).splitlines()[0]}



def witnesses(data,repaired=False):
    """Render the captured event bytes as ground equalities for the kernel."""
    lines = ["import "+("TopDepth" if repaired else "TopPaths"),"namespace NiuePay.TopControl.Paths",
             "set_option autoImplicit false","set_option maxHeartbeats 4000000",""]
    methods = ["normal", "(Mode.branch 0xfedcba9876543210)", "(Mode.retry 221)",
               "(Mode.repeatSEE 221)", "(Mode.serror 1)", "(Mode.serror 0)",
               "(Mode.other 0)", "thumb", "thumb", "arm"]
    if repaired:
        methods.append("pending")
    names = []
    trace = iter(data.splitlines())
    for idx,mode in enumerate(methods):
        title,i,pc,word = next(trace).split()
        require(title=="begin" and i==str(idx),"unexpected probe order")
        a32 = str(idx in (5,7,8,9)).lower()
        calls,attempts = [],[]
        while True:
            kind,*xs = next(trace).split()
            if kind=="event":
                sym,*args = xs
                require(sym in ABI and sym not in PROCS,"unexpected event "+sym)
                calls.append(f'("{sym}",{list(map(int,args))})')
            elif kind=="attempt":
                require(len(xs)==5,"missing attempt field")
                attempts.append("("+",".join(str(int(x)) for x in xs)+")")
            elif kind in ("end","escape"):
                break
            else:
                raise ValueError("unknown trace record "+kind)
        require(len(xs)==2 and (kind=="escape")== (idx==6),"wrong outcome")
        x,y = map(int,xs)
        events = "["+",".join(calls)+"]"
        if kind=="end":
            outcome = f".done {x} ({y}) {events} [{','.join(attempts)}]"
        else:
            require(not attempts,"unexpected escaped decode")
            outcome = f".escaped ⟨{x},{y}⟩ {events}"
        if mode.isalpha():
            mode = "."+mode
        # T16 is deliberately compared to the unrestricted generated tree.
        # The source/target disagreement is recorded in thumb_boundary.
        program = "corrected" if repaired else ("generated" if idx==7 else "(checked sail)")
        name = "native"+str(idx)
        names.append("Paths."+name)
        lines += [f"theorem {name} : inspect {program} {mode} {int(pc)} {int(word)} {a32} =",
                  f"    {outcome} := by rfl'", ""]
    require(next(trace,None) is None,"trailing native data")
    return "\n".join([*lines,"end NiuePay.TopControl.Paths",""]),names


def wrong_payload(text):
    """Keep the observed SError input, but falsify the emitted argument."""
    arm = text.index("theorem native4 ")
    end = text.index("\n\n",arm)
    claim = text[arm:end]
    payload = '("AArch64_TakePhysicalSErrorException",[1])'
    require(claim.count(payload)==1,"missing SError observation")
    changed = claim.replace(payload,payload.replace("[1]","[0]"))
    return (text[:text.index("theorem native0 ")] + changed +
            "\nend NiuePay.TopControl.Paths\n")

