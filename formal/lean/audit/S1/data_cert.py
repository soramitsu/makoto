"""Replay the proof that accepted certificates make a run correct, on new releases of the real compiler."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

import data_goal as goal

static, full, machine, check, digest = goal.static, goal.full, goal.machine, goal.check, goal.digest
ROOT, HERE = goal.ROOT, Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT/"formal/lean/audit/NativeProof"))
import core_witness as core
import dag_witness as dag
import mixed_statement
import receipt_identity as identity

MODULES = ["DataCert"+name for name in "Term Goal Run Alone Quick Steps Asked Decode Calls Moves Instance".split()]
TERM, GOAL, RUN, ALONE, QUICK, STEPS, ASKED, DECODE, CALLS, MOVES, INSTANCE = MODULES
MATCHED, EVIDENCE = "DataCertMatched", "DataCertEvidence"
TRACE = "audit.NativeProof.RuntimeTrace"
# The check that no identity stands for two variables at one place of a goal.
SCOPE = "crates/ukehi/src/scope.rs"
VM = "DataCertVM.lean"
SPACE = "Makoto.S1.Raw.Full.Goal.Cert."
PIN = "6fc8a2f449fa485ae2000f973a1f3e49d343c86184ba0268e84510ccf1124e3f"

MANIFEST = """[package]
name = "%s"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.1.0"
proof_profile = "makoto-linear/3"

[verification]
memory_safety = "required"
arithmetic_safety = "required"
functional_correctness = "required"
concurrency_safety = "required"
verified_dependencies = true
verified_codegen = false
allow_unproven_assumptions = false

[capabilities]
io = true
"""
# The first package is the instance of the Lean proof, the second the product of DataGoalInstance. The third has calls and recursion.
PROGRAMS = {
    "steps": (["twice"],"""fn twice(n: i32) -> i32
    requires 0 <= n
    requires n <= 1000
    ensures result == 2 * n
{
    let mut i: i32 = 0;
    let mut s: i32 = 0;
    while i < n
        invariant 0 <= i
        invariant i <= n
        invariant s == 2 * i
        decreases n - i
    {
        s = s + 2;
        i = i + 1;
    }
    return s;
}
fn main() {}
"""),
    "product": (["product"],"""fn product(n: i32, m: i32) -> i32
    requires 0 <= n
    requires n <= 100
    requires 0 <= m
    requires m <= 100
    ensures result == n * m
{
    let mut i: i32 = 0;
    let mut s: i32 = 0;
    while i < n
        invariant 0 <= i
        invariant i <= n
        invariant s == i * m
        decreases n - i
    {
        let mut j: i32 = 0;
        while j < m
            invariant 0 <= j
            invariant j <= m
            invariant s == i * m + j
            decreases m - j
        {
            s = s + 1;
            j = j + 1;
        }
        i = i + 1;
    }
    return s;
}
fn main() {}
"""),
    "chain": (["bump","twice","down"],"""fn bump(n: i32) -> i32
    requires 0 <= n
    requires n <= 100
    ensures result == n + 1
{
    return n + 1;
}
fn twice(n: i32) -> i32
    requires 0 <= n
    requires n <= 99
    ensures result == n + 2
{
    return bump(bump(n));
}
fn down(n: i32) -> i32
    requires 0 <= n
    ensures result == 0
    decreases n
{
    if n == 0 {
        return 0;
    }
    return down(n - 1);
}
fn main() {}
"""),
}
EXPORT = "native_proof::audit::export"
KEPT = ("id","digest","selector","expected","mixedSource","goal","statement","definitions","branches","weights","calls")


# Lean text of the released data.

def group(xs, sep=","):
    return "["+sep.join(xs)+"]"


def word(b):
    return str(bool(b)).lower()


def spelled(s):
    return json.dumps(s,ensure_ascii=True)


def packed(data):
    """The bytes of a file as one number."""
    return f"unpack {len(data)} {hex(int.from_bytes(data,'little'))}"


def tag(s):
    return packed(bytes.fromhex(identity.file_key(s)))


def one(x):
    ((k,v),) = x.items()
    return k, v


def span(s):
    return f"⟨{s['file']},{s['lo']},{s['hi']}⟩"


def kind(t):
    return "."+t if isinstance(t,str) else f"(.Int .{one(t)[1]})"


def spec(e):
    k = e["kind"]
    if k == "Result":
        text = ".Result"
    else:
        k, v = one(k)
        text = {"Int":lambda: f"(.Int {spelled(v)})","Local":lambda: f"(.Local {v})","Lift":lambda: f"(.Lift {spec(v)})",
                "Binary":lambda: f"(.Binary .{v[0]} {spec(v[1])} {spec(v[2])})"}[k]()
    return f"⟨{text},{kind(e['ty'])},{span(e['span'])}⟩"


def clause(c):
    return f"⟨{spec(c['prop'])},.{c['origin']},{span(c['span'])}⟩"


def operand(o):
    k, v = one(o)
    if k == "Copy":
        return f"(.Copy {v})"
    k, v = one(v)
    check(k == "Int","constant "+k)
    return f"(.Const (.Int {spelled(v['value'])} .{v['ty']}))"


def statement(s, pad):
    k, v = one(s["kind"])
    if k == "Let":
        form, r = one(v["rv"])
        r = f"(.Use {operand(r)})" if form == "Use" else f"(.{form} .{r['op']} {operand(r['lhs'])} {operand(r['rhs'])})"
        text = f".Let {v['dst']} {r}"
    elif k == "Assign":
        check(v["place"]["proj"] == [],"projection")
        text = f".Assign ⟨{v['place']['local']},[]⟩ {operand(v['src'])}"
    elif k == "Return":
        text = ".Return none" if v["value"] is None else f".Return (some {operand(v['value'])})"
    else:
        check(k == "While","statement "+k)
        pad += "  "
        text = (f".While {block(v['head'],pad)} {operand(v['cond'])}\n{pad}{group(map(clause,v['invariants']),','+chr(10)+pad+' ')}\n"
                f"{pad}{group(map(spec,v['decreases']))}\n{pad}{block(v['body'],pad)} false")
    return f"⟨{text},{s['site']},{span(s['span'])}⟩"


def block(b, pad):
    return group([statement(s,pad) for s in b],",\n"+pad+" ")


def local(d):
    k, v = one(d["origin"])
    origin = f"(.Source {spelled(v['name'])} {v['shadow']})" if k == "Source" else f"(.Temp {v})"
    return f"⟨{origin},{kind(d['ty'])},{word(d['ghost'])},{word(d['mutable'])},{span(d['span'])}⟩"


def function(f):
    check(not f["decreases"],"measure of a function")
    code = "none" if f["body"] is None else "some "+block(f["body"],"    ")
    builtin = "none" if f["intrinsic"] is None else "some ."+f["intrinsic"]
    line = ",\n    "
    return (f"  ⟨⟨{spelled(f['name']['module'])},{spelled(f['name']['name'])}⟩,{word(f['public'])},{word(f['test'])},false,false,[],"
            f"{group('⟨%d,.%s⟩'%(p['local'],p['mode']) for p in f['params'])},{kind(f['ret'])}{line}"
            f"{group(map(local,f['locals']),line+' ')}{line}{group(map(clause,f['requires']),line+' ')}{line}"
            f"{group(map(clause,f['ensures']),line+' ')}{line}none,[],{group('.'+e for e in f['effects'])}{line}{code},{builtin},false,"
            f"{span(f['span'])}⟩")


def program(c):
    check(not (c["consts"] or c["examples"] or c["lemmas"] or c["spec_fns"] or c["types"]),"declarations")
    entry = "none" if c["entry"] is None else f"some {c['entry']}"
    return (f"⟨{spelled(c['package'])},{group(map(spelled,c['files']))},[],[],[],[],[\n"+",\n".join(map(function,c["fns"]))+
            f"],[],{entry}⟩")


CONSTRUCTOR = {"Not":"notP","Neg":"neg","BNot":"notB"}


def raw(t, form):
    """A term that Ukehi gives to the checker, as Lean syntax or in the format of DataCertVM."""
    lean = form == "lean"
    match t:
        case ["Int",s] if isinstance(s,str):
            n = dag.integer(s)
            return (f"(.int {n})" if n >= 0 else f"(.int ({n}))") if lean else f"i{n}"
        case ["Var",i] if type(i) is int:
            return f"(.var {i})" if lean else f"v{i}"
        case ["Bool"|"Prop" as k,b] if isinstance(b,bool):
            return f"(.{k.lower()} {word(b)})" if lean else {"Bool":"ft","Prop":"FT"}[k][b]
        case ["Infix",op,a,b]:
            a, b = raw(a,form), raw(b,form)
            return f"(.infixOp .{op.lower()} {a} {b})" if lean else f"({op.lower()} {a} {b})"
        case ["App",["Const",name],xs]:
            xs = [raw(x,form) for x in xs]
            return f"(.app (.const {spelled(name)}) {group(xs)})" if lean else f"({' '.join([name,*xs])})"
    raise ValueError(f"unexpected term {t!r}")


def line(t):
    """The identities, the selector and the goal in the format of DataCertVM."""
    s = t["mixedSource"]
    return (f"{','.join(str(i) for i,_ in s['binders'])} {t['selector']} [{' '.join(f'{i}:{k}' for i,k in s['binders'])}] "
            f"[{' '.join(raw(h,'text') for h in s['hyps'])}] {raw(s['claim'],'text')}")


def rows(xs):
    return group(map(str,xs))


def item(i, t):
    s = t["mixedSource"]
    ds = group(f"({n},.{k.lower()})" for n,k in s["binders"])
    ms = [group((rows(dag.integer(x) for x in r) for r in m),",\n   ") for m in t["branches"]]
    parts = "".join(f"def matrix{i}_{j} : EvidenceReplay.Matrix :=\n  {m}\n" for j,m in enumerate(ms))
    return (f"/-- `{t['id']}` -/\ndef item{i} : Item := ⟨⟨{ds},\n  {raw(s['claim'],'lean')},\n"
            f"  {group((raw(h,'lean') for h in s['hyps']),','+chr(10)+'   ')}⟩,\n  {spelled(t['id'])},{tag(t['digest'])},\n"
            f"  {group(map(rows,t['weights']))},{group(f'matrix{i}_{j}' for j in range(len(ms)))}⟩\n",parts)


def steps(raw_core, traces):
    """The module of the instance. It contains nothing that depends on the build of the compiler."""
    for t in traces:
        names = [i for i,_ in t["mixedSource"]["binders"]]
        check(t["selector"] == "direct" and names == list(range(3,3+len(names))),"another selector or other identities")
    parts = [item(i,t) for i,t in enumerate(traces)]
    return f'''import DataCertQuick

/-! The data of one release. `data_cert.py` writes this file again from a new
    release and compares the two. It holds the Core of the package, the goals
    that Ukehi gives to the checker, and the matrices and weights. The digest
    of the release is not part of it. -/
namespace {SPACE}Steps
open Schema NativeProof
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [Meaning]

/-- The bytes of a number, lowest first. -/
def unpack : Nat → Nat → List UInt8
  | 0,_ => []
  | k+1,n => UInt8.ofNat (n % 256) :: unpack k (n / 256)

/-- The checker with the function numbers of its Core. -/
def checker : DirectAffineGoal.Kernel where
  program := fun
    | 5 => some Addition.compiled
    | 6 => some (Product.compiled 5)
    | 7 => some Comparison.compiled
    | 8 => some (Matrix.compiled 5 6 7)
    | _ => none
  entryId := 8
  addId := 5
  productId := 6
  compareId := 7
  entry := rfl
  adder := rfl
  product := rfl
  cmp := rfl

/-- The file with the Core of the package. -/
def core : List UInt8 :=
  {packed(raw_core)}

def program : Program := {program(json.loads(raw_core))}

'''+"\n".join(m+x for x,m in parts)+f'''
def items : List Item := {group(f"item{i}" for i in range(len(parts)))}

theorem sizes : core.length = {len(raw_core)} ∧ items.length = {len(parts)} := by decide +kernel
end {SPACE}Steps
'''


def calls(traces, some, doc):
    """The calls of the checker on the matrices of these goals."""
    text = f"""import {STEPS}

/-! {doc} -/
namespace {SPACE}Steps
open NativeProof
set_option autoImplicit false
set_option maxRecDepth 65536
set_option linter.unusedSectionVars false

variable [Meaning]
"""
    for i in some:
        ws = traces[i]["weights"]
        text += "\n"+"".join(f"theorem call{i}_{j} : MixedReceipt.invoke checker 16384 matrix{i}_{j} {rows(w)} = true := by decide +kernel\n"
                             for j,w in enumerate(ws))
        each = "".join(f"List.forall_mem_cons.mpr ⟨call{i}_{j}," for j in range(len(ws)))+"nofun"+"⟩"*len(ws)
        text += (f"theorem good{i} : item{i}.Good checker :=\n"
                 f"  ⟨by decide +kernel,by decide +kernel,by decide,rfl,{each}⟩\n")
    return text+f"\nend {SPACE}Steps\n"


def data(raw_core, traces):
    """The modules that hold a release. Two of them hold the calls, so that they can be checked at the same time."""
    check(len(traces) == 10,"number of obligations")
    doc = """The rows of the goals, and the calls of the checker. The kernel of Lean
    interprets the Core of the checker on each matrix."""
    return {STEPS:steps(raw_core,traces),CALLS:calls(traces,range(6),doc),
            MOVES:calls(traces,range(6,10),"The remaining goals, as in `DataCertCalls`.")}


def evidence(base, files, count):
    """The certificate files of this release, as the premise of the instance."""
    check(len(files) == count,"number of certificates")
    parts = [f"def file{i} : List UInt8 :=\n  {packed(data)}\n"
             f"theorem spelled{i} : EvidenceWire.canonical (direct (item{i}.expected base) item{i}.weights) = some file{i} := by\n"
             "  decide +kernel\n" for i,data in enumerate(files)]
    names = range(count)
    return f'''import {INSTANCE}

/-! Written by `data_cert.py`: the certificate files of one release. -/
namespace {SPACE}Steps
open Schema NativeProof
set_option autoImplicit false
set_option maxRecDepth 65536

def base : List UInt8 := {tag(base)}

'''+"\n".join(parts)+f'''
def files : List (List UInt8) := {group(f"file{i}" for i in names)}

theorem released : Released base items files := by
  refine ⟨by decide,?_⟩
  simp only [files,items,List.map_cons,List.map_nil,{",".join(f"spelled{i}" for i in names)}]

/-- The theorem of the instance without a premise about files. The package has no
    specification function, so any meaning of these functions will do. -/
theorem runs (n : Int) (h : 0 ≤ n ∧ n ≤ 1000) :
    ∃ steps, ∀ b : Budget, 0 < b.depth → steps ≤ b.steps →
      ∀ fuel, rank b (⟨Raw.start machine 5 code,[],0⟩ : Config Window) < fuel →
        ∃ out, entry core 5 (argument n) b fuel = .success out ∧ out.value = number (2*n) .I32 :=
  letI : Meaning := ⟨fun _ _ => .int 0,fun _ _ => True⟩
  doubles released n h
end {SPACE}Steps
'''


def matched(kernel):
    """The checker of the instance is the pinned checker of the compiler."""
    core.check_core_pin(json.dumps(kernel,ensure_ascii=False,sort_keys=True,separators=(",",":")).encode())
    text, ids = core.declaration(kernel["fns"])
    check(ids == dict(add_at=5,add_product=6,greater=7,contradiction=8),"function numbers of the checker")
    head = f"""import Lean
import {STEPS}
import {TRACE}
open NativeProof NativeProof.CoreExec NativeProof.Limbs
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
open Lean in
def checkNativeProofAxioms (n : Name) : Elab.Command.CommandElabM Unit := do
  for a in ← collectAxioms n do
    unless #[`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "Unexpected assumption {{a}} in {{n}}"
"""
    return head+text+f"""
theorem sameChecker : actual 5 = {SPACE}Steps.checker.program 5 ∧ actual 6 = {SPACE}Steps.checker.program 6 ∧
    actual 7 = {SPACE}Steps.checker.program 7 ∧ actual 8 = {SPACE}Steps.checker.program 8 := ⟨rfl,rfl,rfl,rfl⟩
"""


# The compiler and its sources.

def toolchain(version, root):
    """The source inventory of `crates/kamotsu/build.rs`. Its digest names the build in every Ofuda."""
    result = {}

    def add(path, name=None):
        if path.is_file():
            result[name or path.relative_to(root).as_posix()] = digest(path.read_bytes())

    def walk(folder, keep=lambda p: True):
        for path in sorted(folder.iterdir()) if folder.is_dir() else ():
            if path.name.startswith(".") or path.is_symlink():
                continue
            if path.is_dir():
                walk(path,keep)
            elif keep(path):
                add(path)

    lean, saniwa = root/"formal/lean", root/"formal/saniwa"
    for path in (root/"Cargo.toml",root/"Cargo.lock"):
        add(path)
    for crate in sorted((root/"crates").iterdir()):
        if crate.is_dir():
            add(crate/"Cargo.toml")
            add(crate/"build.rs")
            walk(crate/"src")
    walk(root/"crates/makoto-cgen/vendor/mimalloc",lambda p: p.suffix in (".c",".h"))
    for name in ("lean-toolchain","lean-toolchain.sha256","Makoto.lean","lakefile.toml","lake-manifest.json"):
        add(lean/name)
    walk(lean/"Makoto",lambda p: p.suffix == ".lean")
    for path in saniwa.iterdir():
        if path.suffix == ".lean" or path.name in ("lakefile.toml","lake-manifest.json","lean-toolchain"):
            add(path)
    walk(saniwa/"Saniwa",lambda p: p.suffix == ".lean")
    # The packages that `std_identity` embeds next to the files directly in std/.
    for folder in (root/"std",*(root/"std"/name/"src" for name in ("text","collections","uint","bigint"))):
        for path in folder.iterdir():
            if path.suffix == ".mkt" and not path.name.startswith(".") and not path.is_symlink():
                add(path,"std/"+path.name)
    ukehi = root/"crates/ukehi/src"
    check(all(p.relative_to(root).as_posix() in result for p in ukehi.rglob("*") if p.is_file() and p.name != ".DS_Store") and
          {goal.SYMEX,SCOPE,"crates/kamotsu/src/native_proof/mod.rs"} <= set(result),"sources of the compiler")
    return [list(x) for x in sorted(result.items(),key=lambda x: x[0].encode())]+[["rustc",version]]


def build(tree, root):
    """Build a copy of the sources in its own target folder."""
    tree.mkdir()
    for name in ("Cargo.toml","Cargo.lock"):
        shutil.copyfile(root/name,tree/name)
    for name in ("crates","std","examples"):
        shutil.copytree(root/name,tree/name,ignore=shutil.ignore_patterns("target",".git"))
    for name in ("formal/lean","formal/saniwa"):
        shutil.copytree(root/name,tree/name,ignore=shutil.ignore_patterns(".lake","audit"))
    (tree/"crates/ukehi/examples").mkdir(exist_ok=True)
    shutil.copyfile(goal.HERE/goal.HARNESS,tree/"crates/ukehi/examples"/goal.HARNESS)
    env = dict(os.environ,CARGO_TARGET_DIR=str(tree/"target"))

    def cargo(*args):
        out = subprocess.run(["cargo",args[0],"-q","-j2","--release","--locked","--offline",*args[1:],
                              "--message-format=json-render-diagnostics"],cwd=tree,env=env,check=True,stdout=subprocess.PIPE,text=True)
        found = [x for x in map(json.loads,out.stdout.splitlines()) if x.get("executable")]
        check(len(found) == 1,"executables")
        return Path(found[0]["executable"])

    return dict(kamotsu=cargo("build","-p","kamotsu","--bin","kamotsu"),makotoc=cargo("build","-p","makotoc","--bin","makotoc"),
                harness=cargo("test","-p","kamotsu","--lib","--no-run"),
                corpus=cargo("build","-p","ukehi","--example",goal.HARNESS[:-3]))


def reuse(tree, rust):
    """The binaries of an earlier run, if its sources are the present ones."""
    harness = tree/"crates/ukehi/examples"/goal.HARNESS
    check(toolchain(rust[-1][1],tree) == rust and harness.read_bytes() == (goal.HERE/goal.HARNESS).read_bytes(),
          "the binaries come from other sources")
    target = tree/"target/release"
    (test,) = [p for p in (target/"deps").glob("kamotsu-*") if p.suffix == "" and EXPORT.encode() in p.read_bytes()]
    return dict(kamotsu=target/"kamotsu",makotoc=target/"makotoc",harness=test,corpus=target/"examples"/goal.HARNESS[:-3])


def native(cwd, *args, **more):
    env = dict(PATH="/usr/bin:/bin:/usr/sbin:/sbin",HOME=os.environ["HOME"],TMPDIR=os.environ.get("TMPDIR","/tmp"),
               KAMOTSU_EVIDENCE_CACHE="off",**more)
    return subprocess.run([str(x) for x in args],cwd=cwd,env=env,stdout=subprocess.PIPE,stderr=subprocess.PIPE)


def success(r, what):
    check(r.returncode == 0,f"{what}\n{(r.stdout+r.stderr).decode()[-3000:]}")
    return r.stdout


def package(folder, name, text):
    (folder/"src").mkdir(parents=True)
    (folder/"Kamotsu.toml").write_text(MANIFEST%name)
    (folder/"src/main.mkt").write_text(text)


# Functions with an obligation that is not valid. The compiler must leave exactly this one open.
NEXT = """fn next(n: i32) -> i32
    ensures result == n + 1
{
    return n + 1;
}
fn main() {}
"""
FALSE = {
    "twice": (PROGRAMS["steps"][1].replace("ensures result == 2 * n","ensures result == 2 * n + 1"),"main::twice#s8.postcondition.1"),
    "product": (PROGRAMS["product"][1].replace("ensures result == n * m","ensures result == n * m + 1"),"main::product#s13.postcondition.1"),
    "next": (NEXT,"main::next#s0.overflow.1"),
}


def left_open(work, tools, name):
    text, key = FALSE[name]
    check(text not in (x[1] for x in PROGRAMS.values()),"contract")
    pkg = work/"false"/name
    package(pkg,name,text)
    r = native(pkg,tools["kamotsu"],"check")
    seen = set(re.findall(r"open obligation `([^`]+)`",r.stderr.decode()))
    check(r.returncode == 1 and seen == {key},f"false obligation of {name}: {seen}")
    return f"The compiler leaves {key} open"


def release(work, tools, name):
    """Release a package, verify it, and write down what the proof uses."""
    _, text = PROGRAMS[name]
    pkg, out = work/"packages"/name, work/"generated"/name
    package(pkg,name,text)
    out.mkdir(parents=True)
    # The flag allows a local release without a signed review of the package.
    success(native(pkg,tools["kamotsu"],"build","--release","--unreviewed","--native-proofs"),"release of "+name)
    folder = pkg/"target/release"
    success(native(pkg,tools["kamotsu"],"verify","--unreviewed",folder/(name+".ofuda"),folder/name),"verification of "+name)
    (out/"core.json").write_bytes(success(native(pkg,tools["makotoc"],"emit-core","."),"Core of "+name).removesuffix(b"\n"))
    shutil.copyfile(folder/(name+".ofuda"),out/"ofuda.json")
    ofuda = json.loads((out/"ofuda.json").read_bytes())
    for i, x in enumerate(ofuda["obligations"]):
        file = folder/(name+".evidence")/identity.file_key(x["evidence"])
        shutil.copyfile(file,out/f"{i}.cert")
        trace = work/"trace.json"
        success(native(work,tools["harness"],"--ignored","--exact",EXPORT,MAKOTO_AUDIT_PACKAGE=str(pkg),MAKOTO_AUDIT_GOAL=x["id"],
                       MAKOTO_AUDIT_EVIDENCE=str(file),MAKOTO_AUDIT_TRACE=str(trace)),"goal "+x["id"])
        t = json.loads(trace.read_bytes())
        (out/f"{i}.goal.json").write_bytes(static.rust.canonical({k:t[k] for k in KEPT}))
        kernel = static.rust.canonical(t["kernel"])
        target = work/"generated/kernel.json"
        check(not target.exists() or target.read_bytes() == kernel,"another checker")
        target.write_bytes(kernel)
        trace.unlink()


def load(folder):
    return {p.relative_to(folder).as_posix():p.read_bytes() for p in sorted(folder.rglob("*")) if p.is_file()}


def measure(files, name):
    """Follow one release from its Ofuda to the raw goals and the matrices, without running anything."""
    ofuda, raw_core = json.loads(files[name+"/ofuda.json"]), files[name+"/core.json"]
    check(raw_core == static.rust.canonical(json.loads(raw_core)) and identity.tagged("core",raw_core) == ofuda["core"],"Core")
    check(ofuda["toolchain"]["build"] == identity.tagged("tool",static.rust.canonical(json.loads(files["toolchain.json"]))),
          "the release comes from other sources")
    check(ofuda["assumptions"] == [] and all(x["axioms"] == [] for x in ofuda["obligations"]),"assumptions")
    traces = [json.loads(files[f"{name}/{i}.goal.json"]) for i in range(len(ofuda["obligations"]))]
    for t in traces:
        mixed_statement.render(t["mixedSource"],t["goal"],t["statement"])
    (definitions,) = {t["definitions"] for t in traces}
    prelude, defs, goals, base = identity.domain_inputs(definitions,[(t["id"],t["statement"]) for t in traces],ofuda["toolchain"])
    check((prelude,defs,base) == (ofuda["toolchain"]["prelude"],ofuda["definitions"],ofuda["base"]),"base of the release")
    for i,(t,(key,tagged),x) in enumerate(zip(traces,goals,ofuda["obligations"],strict=True)):
        data = files[f"{name}/{i}.cert"]
        cert = json.loads(data)
        who = dict(profile=identity.PROFILE,base=base,id=key,goal=tagged)
        check(data == static.rust.canonical(cert) and identity.tagged("evidence",data) == x["evidence"],"certificate file")
        check((x["id"],x["goal"],x["status"]) == (key,tagged,"proved") == (t["id"],t["digest"],"proved"),"obligation")
        check(t["expected"] == who and all(cert[k] == v for k,v in who.items()),"identity of a certificate")
        check(cert["translation"] == t["selector"] and cert["weights"] == t["weights"],"certificate")
        if t["selector"] == "direct":
            check(set(cert) == {*who,"translation","weights"},"fields of a direct certificate")
            for m, ws, call in zip(t["branches"],cert["weights"],t["calls"],strict=True):
                check(core.matrix([[dag.integer(c) for c in r] for r in m],ws)[0] == call,"arguments of the checker")
    return traces, dict(obligations=len(traces),selectors=dict(sorted(Counter(t["selector"] for t in traces).items())),
                        core=ofuda["core"],base=base)


def lines_of(traces):
    return "".join(line(t)+"\n" for t in traces).encode()


# The Lean sources.

def sources():
    return {name:(HERE/(name+".lean")).read_text() for name in MODULES}


def parents(new):
    """The older modules that the new ones import, with those of the certificate checker."""
    known = {**goal.parents(),**goal.sources(),**new}
    waiting = [TRACE,*(x for text in known.values() for x in machine.scalar.imports(text))]
    while waiting:
        name = waiting.pop()
        if name not in known:
            known[name] = (ROOT/"formal/lean"/(name.replace(".","/")+".lean")).read_text()
            waiting.extend(machine.scalar.imports(known[name]))
    return {name:text for name,text in machine.closure(known,[*MODULES,TRACE]).items() if name not in new}


def theorems(new):
    result = []
    for name, text in new.items():
        space = SPACE+("Steps." if name in MODULES[MODULES.index(STEPS):]+[EVIDENCE] else "")
        result.extend(space+key for key in re.findall(r"^(?:@\[\S+\] )?theorem (\S+)",text,re.M))
    return result


def audit(new):
    """Every theorem of these modules may use only the three standard assumptions."""
    return machine.scalar.verified.theorem_audit(list(new),theorems(new),[ALONE,list(new)[-1]])


def audit_release(made):
    keys = theorems({EVIDENCE:made[EVIDENCE]})+["sameChecker"]
    return machine.scalar.verified.theorem_audit([MATCHED,EVIDENCE],keys,[MATCHED,EVIDENCE])


# A changed definition or statement, and the theorem that must be the first to fail.
PROOFS = {
    "FormulaEquality": (TERM,"if x.1 = y.1 ∧ x.1 ≠ .proposition then some (.proposition,r)","if x.1 = y.1 then some (.proposition,r)",
                        TERM,"binaryAgrees"),
    "SwappedOperands": (TERM,"(.infixOp .sub x.2 y.2)","(.infixOp .sub y.2 x.2)",TERM,"binaryAgrees"),
    "FloorQuotient": (TERM,'(.app (.const "Int.tdiv") [x.2,y.2])',"(.infixOp .div x.2 y.2)",TERM,"binaryAgrees"),
    "LooseOrder": (TERM,"(.infixOp .lt x.2 y.2)","(.infixOp .le x.2 y.2)",TERM,"binaryAgrees"),
    "FormulaConditional": (TERM,"q.1 = .proposition ∧ x.1 = y.1 ∧ x.1 ≠ .proposition then","q.1 = .proposition ∧ x.1 = y.1 then",
                           TERM,"agrees"),
    "WideLiteral": (TERM,"| .int n => if -(2^127) ≤ n ∧ n < 2^127 then some (.integer,.int n) else none",
                    "| .int n => some (.integer,.int n)",TERM,"agrees"),
    "OpenVariable": (TERM,"if xs.any (fun x => x.name = .free i ty) then (carrierOf ty).map fun k => (k,.var (ids i)) else none",
                     "(carrierOf ty).map fun k => (k,.var (ids i))",TERM,"agrees"),
    "WrongWord": (TERM,'| .band => some "Makoto.band" | .bor => some "Makoto.bor"','| .band => some "Makoto.bor" | .bor => some "Makoto.band"',
                  TERM,"agrees"),
    "LostNegation": (TERM,"some (.proposition,.unary .notP x.2)","some (.proposition,x.2)",TERM,"agrees"),
    "UnitVariable": (TERM,"  | .Bool => some .boolean\n","  | .Bool => some .boolean\n  | .Unit => some .unit\n",GOAL,"readsFrom"),
    "WrongKind": (GOAL,"| .Bool => some .bool","| .Bool => some .prop",GOAL,"typedFrom"),
    "SharedIdentity": (GOAL,"guard (MixedDeclarations.initialize ds 0).isSome","guard true",GOAL,"unpack"),
    "OtherClaim": (GOAL,"let claim ← formula g.binders ids d g.claim","let claim ← formula g.binders ids d (.prop true)",GOAL,"unpack"),
    "ClaimAsPremise": (GOAL,"let premises ← (kept keep g.hyps).mapM","let premises ← (g.claim::kept keep g.hyps).mapM",GOAL,"unpack"),
    "AnyAnswer": (RUN,"| some q => decide (c.replay k q = some ())","| some _ => true",RUN,"certified"),
    "NoQuestion": (RUN,"= some ())\n  | none => false","= some ())\n  | none => true",RUN,"certified"),
    "NoCertificate": (RUN,"  | _,_ => false","  | _,_ => true",RUN,"settledAll"),
    "FewerPremises": (RUN,"(settled : ∀ g ∈ gs, g.cls ≠ .termination → Settled k p g)",
                      "(settled : ∀ g ∈ gs, g.cls ≠ .termination → g.cls ≠ .overflow → Settled k p g)",RUN,"certifiedRun"),
    "OpenTermination": (RUN,"    (settled : ∀ g ∈ gs, Settled k p g) (finite","    (settled : ∀ g ∈ gs, g.cls ≠ .termination → Settled k p g) (finite",
                        RUN,"certifiedTotal"),
    "NoCoverage": (ALONE,"(covered : coversAll k cs gs = true) (good","(good",ALONE,"certificatesCalls"),
    "NoCalleeCoverage": (ALONE,"∃ gs, goals p f = some gs ∧ coversAll k (cs i) gs = true","∃ gs, goals p f = some gs",ALONE,"settledBy"),
    "AnyLevel": (ALONE,"(levels : layered p = true)\n","\n",ALONE,"certificatesStackTotal"),
    "WrongSort": (QUICK,"if e.1 ≤ x.1 then e::x::xs","if x.1 ≤ e.1 then e::x::xs",QUICK,"increasing"),
    "RepeatedColumn": (QUICK,"if used.Nodup then some ((order (used.zipIdx 1)).map (·.2)) else none",
                       "some ((order (used.zipIdx 1)).map (·.2))",QUICK,"sameColumns"),
    "NoLimit": (QUICK,"if MixedVisitLimits.eligible q.claim q.premises then","if true then",QUICK,"sameRows"),
    "OtherMatrix": (STEPS,"def matrix0_0 : EvidenceReplay.Matrix :=\n  [[-1,","def matrix0_0 : EvidenceReplay.Matrix :=\n  [[1,",CALLS,"call0_0"),
    "NoWeight": (STEPS,"[[1]],[matrix0_0]","[[0]],[matrix0_0]",CALLS,"good0"),
    "OtherGoal": (STEPS,"def item0 : Item := ⟨⟨[(3,.int),(4,.int),(5,.int)],\n  (.infixOp .le (.int 0) (.var 4))",
                  "def item0 : Item := ⟨⟨[(3,.int),(4,.int),(5,.int)],\n  (.infixOp .le (.int 0) (.var 5))",ASKED,"asked"),
    "OtherProgram": (STEPS,"(.Binary .Lt ","(.Binary .Le ",DECODE,"decoded"),
    "WiderDomain": (INSTANCE,"(h : 0 ≤ n ∧ n ≤ 1000) : Requires","(h : 0 ≤ n ∧ n ≤ 1001) : Requires",INSTANCE,"requires"),
    "OtherResult": (INSTANCE,"out.value = number (2*n) .I32","out.value = number (2*n+1) .I32",INSTANCE,"doubles"),
}


def between(new, first, last):
    """Modules that have to be rebuilt to see a changed `first` in `last`."""
    affected, wanted = {first}, {last}
    for name in MODULES[MODULES.index(first)+1:]:
        if affected & set(machine.scalar.imports(new[name])):
            affected.add(name)
    for name in reversed(MODULES[:MODULES.index(last)]):
        if any(name in machine.scalar.imports(new[x]) for x in wanted):
            wanted.add(name)
    return [name for name in MODULES if name in affected & wanted]


def stops(label, folder, tree, last, text, theorem):
    """The module must fail at this theorem and nowhere before."""
    begin, end, text = static.statement(text,theorem)
    (folder/(last+".lean")).write_text(text)
    r = full.lean(tree,[last+".lean"],[folder])
    errors = [int(x) for x in re.findall(re.escape(last)+r"\.lean:(\d+):\d+: error",r.stdout)]
    check(r.returncode != 0 and errors and all(begin <= x <= end for x in errors),
          f"{label} did not stop at {theorem}\n{r.stdout[-1800:]}")
    result = f"{theorem} rejected {label}"
    print(result,flush=True)
    return result


def reject(work, tree, new, label):
    first, old, changed, last, theorem = PROOFS[label]
    check(new[first].count(old) == 1,"mutation site changed: "+label)
    folder = work/"proofs"/label
    folder.mkdir(parents=True)
    altered = new | {first:new[first].replace(old,changed)}
    for name in between(new,first,last)[:-1]:
        (folder/(name+".lean")).write_text(altered[name])
        r = full.lean(tree,["-o",name+".olean",name+".lean"],[folder])
        check(r.returncode == 0,f"{label} failed early in {name}\n{r.stdout[-1800:]}")
    return stops(label,folder,tree,last,altered[last],theorem)


# A changed file of the release, for the module that contains its certificates.
FILES = {"OtherBase": "def base : List UInt8 := unpack 32 0x","OtherFile": "def file0 : List UInt8 :=\n  unpack 270 0x"}


def flip(text, start):
    """Change the second hexadecimal digit after a unique text."""
    check(text.count(start) == 1,"mutation site changed: "+start)
    i = text.index(start)+len(start)+1
    return text[:i]+format(int(text[i],16)^1,"x")+text[i+1:]


def reject_file(work, tree, text, label):
    folder = work/"proofs"/label
    folder.mkdir(parents=True)
    return stops(label,folder,tree,EVIDENCE,flip(text,FILES[label]),"spelled0")


# Changed evidence for the comparison program, and the lines that must report it.

def other_weight(files):
    cert = json.loads(files["3.cert"])
    row = cert["weights"][0]
    row[next(i for i,w in enumerate(row) if w)] += 1
    files["3.cert"] = static.rust.canonical(cert)


def swapped(files):
    files["3.cert"], files["4.cert"] = files["4.cert"], files["3.cert"]


def longer(files):
    files["3.cert"] += b"\n"


def other_goal(files):
    rows = files["goals.txt"].split(b"\n")
    check(rows[3].count(b"(le i0 v12)") == 1,"mutation site changed: goal")
    rows[3] = rows[3].replace(b"(le i0 v12)",b"(lt i0 v12)")
    files["goals.txt"] = b"\n".join(rows)


SAME, OTHER = "the goal of Ukehi", "ANOTHER GOAL"
CHANGES = {
    "OtherWeight": (other_weight,[f"twice.3 {SAME}, direct, refused"]),
    "SwappedFiles": (swapped,[f"twice.3 {SAME}, direct, refused",f"twice.4 {SAME}, direct, refused"]),
    "LongerFile": (longer,[f"twice.3 {SAME}, direct, refused"]),
    "OtherTerm": (other_goal,[f"twice.3 {OTHER}, direct, accepted"]),
}


# Changed files that must not pass the comparison of a release with its Ofuda.

def edit(name, change):
    def apply(files):
        value = json.loads(files[name])
        change(value)
        files[name] = static.rust.canonical(value)
    return apply


def reverse_hypotheses(t):
    t["mixedSource"]["hyps"].reverse()


def other_statement(t):
    t["statement"] = t["statement"].replace("≤","<",1)


def other_row(t):
    t["branches"][0][0][0] = str(int(t["branches"][0][0][0])+1)


def other_source(t):
    next(row for row in t if row[0] == goal.SYMEX)[1] = "0"*64


def other_core(t):
    t["package"] = "other"


def assumed(t):
    t["obligations"][0]["axioms"] = ["assumed"]


LINKS = {
    "OtherWeight": (edit("steps/3.cert",lambda t: t["weights"][0].reverse()),"certificate file"),
    "OtherOrder": (edit("steps/3.goal.json",reverse_hypotheses),None),
    "OtherStatement": (edit("steps/3.goal.json",other_statement),None),
    "OtherRow": (edit("steps/0.goal.json",other_row),"arguments of the checker"),
    "OtherSource": (edit("toolchain.json",other_source),"the release comes from other sources"),
    "OtherCore": (edit("steps/core.json",other_core),"Core"),
    "Assumption": (edit("steps/ofuda.json",assumed),"assumptions"),
}


def refused(action):
    """The first line of the refusal, or `None`."""
    try:
        action()
    except ValueError as e:
        return str(e).splitlines()[0]
    return None


def linked(files):
    """Each changed file breaks the way from the Ofuda to the matrices."""
    result = []
    for label, (change,why) in LINKS.items():
        altered = dict(files)
        change(altered)
        seen = refused(lambda: measure(altered,"steps"))
        check(altered != files and seen and why in (None,seen),f"unnoticed change {label}: {seen}")
        result.append(f"The comparison with the Ofuda refused {label}: {seen}")
    kernel = json.loads(files["kernel.json"])
    kernel["package"] = "other"
    check(refused(lambda: matched(kernel)),"unnoticed checker")
    return result+["The comparison with the pinned checker refused OtherKernel"]


def compare(report, info):
    check(report["inputs"] == info,"different sources")


def inputs(new, old, rust):
    return dict(lean=machine.digests(new),parents=machine.digests(old),vm=digest((HERE/VM).read_bytes()),
                harness=digest((goal.HERE/goal.HARNESS).read_bytes()),rust=dict(rust),
                driver=digest(Path(__file__).read_bytes().replace(PIN.encode(),b"") if PIN else Path(__file__).read_bytes()))


def exercise(tree, *args):
    """Run the comparison program with the largest stack of the main thread."""
    env = dict(os.environ,LEAN_PATH=str(tree),LEAN_NUM_THREADS="1")
    return subprocess.run(["sh","-c",'ulimit -s "$(ulimit -H -s)" && exec lean "$@"',"lean","-j1","-s131072","-M6800",
                           "--run",VM,*map(str,args)],cwd=tree,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)


def transcript(name, traces):
    """The lines for a release in which all direct certificates are accepted."""
    fns = [re.match(r"main::(\w+)#",t["id"])[1] for t in traces]
    check(set(fns) == set(PROGRAMS[name][0]) and fns == sorted(fns,key=PROGRAMS[name][0].index),"functions of "+name)
    return [f"{fns[i]}.{i} {SAME}, {t['selector']}, {'accepted' if t['selector'] == 'direct' else 'another selector'}"
            for i,t in enumerate(traces)]


def counted(lines, stats):
    """Compare the transcript of the corpus with the number of obligations of Ukehi."""
    seen, reasons = {}, {}
    for text in lines:
        if m := re.fullmatch(r"(\S+): (\d+) obligations, (\d+) with a question",text):
            seen[m[1]] = (int(m[2]),int(m[3]))
        else:
            m = re.fullmatch(r"refused for ([a-z ]+): (\d+)",text)
            check(m,"unexpected line "+text)
            reasons[m[1]] = int(m[2])
    check({k:v[0] for k,v in seen.items()} == {k:v["obligations"] for k,v in stats["batches"].items()},"different corpus")
    total, asked = (sum(v[i] for v in seen.values()) for i in (0,1))
    check(total-asked == sum(reasons.values()),"reasons")
    return dict(programs=len(seen),obligations=total,questions=asked,refused=reasons)


def corpus_files(files):
    return {k.removeprefix("corpus/"):v for k,v in files.items() if k.startswith("corpus/")}


def validate(report, info, files, new):
    compare(report,info)
    for first in ("lean","rust"):
        changed = json.loads(json.dumps(info))
        changed[first][sorted(changed[first])[0]] = "0"*64
        check(refused(lambda: compare(report,changed)),"unnoticed source")
    check(report["files"] == {k:digest(v) for k,v in files.items()},"different files")
    rows, coverage = {}, {}
    for name in PROGRAMS:
        rows[name], coverage[name] = measure(files,name)
        check(files[name+"/goals.txt"] == lines_of(rows[name]),"goals of "+name)
        check(report["replayed"][name] == transcript(name,rows[name]),"replay of "+name)
    check(report["coverage"] == coverage,"coverage")
    current(files,rows["steps"],new)
    check(report["linked"] == linked(files),"links")
    check(set(report["proof"]) == set(info["lean"])|set(info["parents"])|{EVIDENCE,MATCHED},"missing module replay")
    check(all("sorryAx" not in x and "error:" not in x for xs in report["proof"].values() for x in xs),"invalid checker output")
    check(len(report["audit"]) == 2 and all(re.fullmatch(r"Audited \d+ theorem declarations\.",x) for x in report["audit"]),
          "assumption audit")
    check(report["rejected"] == [f"{PROOFS[k][4]} rejected {k}" for k in PROOFS]+[f"spelled0 rejected {k}" for k in FILES],
          "missing proof control")
    check(report["changed"] == {k:v[1] for k,v in CHANGES.items()},"missing evidence control")
    check(report["contracts"] == [f"The compiler leaves {key} open" for _,key in FALSE.values()],"missing contract control")
    total = counted(report["corpus"],goal.measure(corpus_files(files)))
    print(*report["audit"],sep="\n")
    for name, row in coverage.items():
        print(f"{name}: {row['obligations']} obligations, {row['selectors'].get('direct',0)} with an accepted direct certificate.")
    print(f"Corpus: {total['questions']} of {total['obligations']} obligations have a question. Refused: "
          +(", ".join(f"{n} for {k}" for k,n in total["refused"].items()) or "none")+".")
    print(f"{len(report['rejected'])} changed proofs, {len(CHANGES)} changed files and {len(LINKS)+1} changed links rejected.")


def current(files, traces, new):
    made = data(files["steps/core.json"],traces)
    check(all(new[name] == text for name,text in made.items()),
          "the data modules are not those of this release: use --data to write them again")


def rerun(work, jobs, new, root, earlier):
    work.mkdir()
    version = subprocess.run(["rustc","-vV"],check=True,stdout=subprocess.PIPE,text=True).stdout.rstrip()
    rust = toolchain(version,root)
    old = parents(new)
    info = inputs(new,old,rust)
    tools = reuse(earlier,rust) if earlier else build(work/"source",root)
    (work/"generated").mkdir()
    (work/"generated/toolchain.json").write_bytes(static.rust.canonical(rust))
    for name in PROGRAMS:
        release(work,tools,name)
    contracts = [left_open(work,tools,name) for name in FALSE]
    (work/"generated/corpus").mkdir()
    subprocess.run([tools["corpus"],work/"generated/corpus"],check=True,cwd=work)
    files = load(work/"generated")
    rows, coverage = {}, {}
    for name in PROGRAMS:
        rows[name], coverage[name] = measure(files,name)
        (work/"generated"/name/"goals.txt").write_bytes(lines_of(rows[name]))
    files = load(work/"generated")
    current(files,rows["steps"],new)
    made = {MATCHED:matched(json.loads(files["kernel.json"])),
            EVIDENCE:evidence(coverage["steps"]["base"],[files[f"steps/{i}.cert"] for i in range(len(rows["steps"]))],len(rows["steps"]))}
    print("Released",*PROGRAMS,flush=True)
    tree = work/"lean"
    tree.mkdir()
    proof = machine.replay(tree,{**old,**new},jobs)
    proof |= machine.replay(tree,made,jobs)
    audited = machine.execute(tree,["--stdin"],audit(new))+machine.execute(tree,["--stdin"],audit_release(made))
    print(*audited,sep="\n",flush=True)
    (tree/VM).write_bytes((HERE/VM).read_bytes())
    replayed = {}
    for name in PROGRAMS:
        r = exercise(tree,"release",work/"generated"/name,*PROGRAMS[name][0])
        replayed[name] = r.stdout.splitlines()
        check(r.returncode == 0 and replayed[name] == transcript(name,rows[name]),"replay of "+name+"\n"+r.stdout[-3000:])
    r = exercise(tree,"corpus",work/"generated/corpus")
    check(r.returncode == 0,"corpus\n"+r.stdout[-3000:])
    corpus = r.stdout.splitlines()
    changed = {}
    for label, (change,expected) in CHANGES.items():
        altered = {k.removeprefix("steps/"):v for k,v in files.items() if k.startswith("steps/")}
        change(altered)
        folder = work/"changed"/label
        folder.mkdir(parents=True)
        for key, data in altered.items():
            (folder/key).write_bytes(data)
        r = exercise(tree,"release",folder,"twice")
        good = transcript("steps",rows["steps"])
        changed[label] = [x for x in r.stdout.splitlines() if x not in good and not x.startswith("  ")]
        check(r.returncode == 1 and changed[label] == expected,f"unnoticed evidence {label}\n{r.stdout[-3000:]}")
        print("Refused evidence",label,flush=True)
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        rejected = list(pool.map(lambda label: reject(work,tree,new,label),PROOFS))
        rejected += pool.map(lambda label: reject_file(work,tree,made[EVIDENCE],label),FILES)
    report = dict(inputs=info,files={k:digest(v) for k,v in files.items()},coverage=coverage,contracts=contracts,proof=proof,
                  audit=audited,replayed=replayed,corpus=corpus,changed=changed,rejected=rejected,linked=linked(files))
    text = machine.scalar.canonical(report)
    (work/"report.json").write_bytes(text)
    validate(json.loads(text),info,files,new)
    check(inputs(sources(),parents(sources()),toolchain(version,root)) == info,"inputs changed during replay")
    print(digest(text),flush=True)
    check(digest(text) == PIN,"different report")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--work",type=Path,help="new folder for a complete run")
    mode.add_argument("--archive",type=Path,help="folder of an earlier complete run")
    mode.add_argument("--data",type=Path,help="folder of an earlier run: write the data modules again from its release")
    parser.add_argument("--jobs",type=int,default=2,choices=range(1,5))
    parser.add_argument("--source",type=Path,default=ROOT,help="folder with the Rust sources, by default this repository")
    parser.add_argument("--tools",type=Path,help="source folder of an earlier run whose binaries are used again")
    args = parser.parse_args()
    if args.data:
        files = load(args.data.resolve()/"generated")
        for name, text in data(files["steps/core.json"],measure(files,"steps")[0]).items():
            (HERE/(name+".lean")).write_text(text)
        return
    new = sources()
    if args.archive:
        folder = args.archive.resolve()
        raw_report = (folder/"report.json").read_bytes()
        check(digest(raw_report) == PIN,"wrong report digest")
        files = load(folder/"generated")
        version = json.loads(files["toolchain.json"])[-1][1]
        validate(json.loads(raw_report),inputs(new,parents(new),toolchain(version,args.source.resolve())),files,new)
        print("No Rust or Lean execution.")
        return
    rerun(args.work.resolve(),args.jobs,new,args.source.resolve(),args.tools and args.tools.resolve())


if __name__ == "__main__":
    main()
