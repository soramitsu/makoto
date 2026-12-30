"""Build and test the separately pinned `update_fbits` runtime candidate and audit its siblings.

The candidate is the qualified policy model with one edit in lib/sail.c. A fresh run (--out)
compiles it twice, repeats every trial whose program reaches the runtime primitive among the
semantic drivers, replays the Lean proofs and runs the controls. The portable check (--archive)
uses no compiler: it re-derives the patches, sources, call-site bounds, control-flow table,
symbol dependencies and proof inventory, and authenticates the recorded native output.
"""
import argparse
import difflib
import gzip
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

import operand_proofs as proof
import runtime_repair_sites as sites
import semantics_bits as bits
import integrated_proof as memory
import semantics_ir as ir
from operand_proofs import HERE, check, digest, read, serialized

policy,build = ir.policy,ir.policy.build
MODULES = ["RuntimeRepairFixed","RuntimeRepairDefects","RuntimeRepairGuards"]
# Every identity below was produced by a fresh run and is compared by every later run.
PINS = {
    "sail.c":"e06cd6c1dff1045ad8f76f38a5c2e97c2c78c97eb0480ac94b5c59ae61ed2b93",
    "update.patch":"660253a0bc923b1a16e97f65f61334302ccbf0623e3259ccedbd5984e9c77f0b",
    "proposed sail.c":"957848a9af03511629108904afa891b70e3e520bd103b8586ceeae28ac1c8b4b",
    "proposal.patch":"1acc430f09947cd9c1c271ea5d5546408f0f2c40804eb6f4d4fe37be5dfcac4e",
    "sail.c.ll":"b56580b9bdd39163bd0d8602b317dda936ddef151ac3074f34db6d9353c790e2",
    "tags.ll":"f00d50b0f86832b0ed2ec12cd16157945449874a9dd4f7a3baeec91fe06ad79b",
    "rows.txt":"4ce0918816635f3594f1e7a57d4761cc4bcab3993b509af280a1759b76f5cc86",
    "probe.txt":"17b89f6398c6202c5b3ba8677c652ab32ad288a35c7a8f6f545ae268e88434b7",
    "native.json":"fe8fd9bdcf413c5256699317c6d1261171894f928a702931ff9e812e9d47e0c2",
}
REPORT = "6e8ea8a2e252719466164373ad2c857844f819a6de0707c52a48876173468ab9"
# Recorded artifacts on the original runtime. They are read and never written.
ORIGINALS = {
    "armv9-policy-20261222/armv9":
        "6fffa741399b2e97a4923c4b6b41d4e0a7dc5ee54d7ec94c5a4d7ca81cbdcb65",
    "armv9-policy-20261222/armv9.c":
        "74b5d1e22aca1a8baaeadbc633f640eac2c1a6bba1ddf7afcf3a1a37fca46014",
    "armv9-policy-20261222/armv9.o":
        "b57f60bd865fd8bcedba88e2282fe183bb0b1cb9c56525123e33538e569a1ec1",
    "armv9-policy-20261222/lib/sail.c":
        "6039a7dea71d6d06f95578187aa64555a515c1330c98d05a770eefe6370a331f",
    "qualification-integrated-20261222/policy/report.json":
        "49d9fbd14e2ae3a0388ff21f6231bf8d8dfc3a256f1bf32290878a4a7e5a1597",
    "qualification-semantics-20261222/ir/report.json":
        "4b5045d67e55c4c1ed740062378bbd43329da82c3088bd4238f1fbf0a041e86a",
    "qualification-semantics-20261222/ir/flow.bin":
        "290bacba347746614ff9e3b946224f85c7ccdee399edc97ae091ba2c2d180901",
    "qualification-semantics-20261222/ir/sail.c.ll.gz":
        "ed7ff4c3523a8c5b48454965fd3ce05da8ffd9ad5740c8d111d89160fb8ad69d",
    "qualification-semantics-20261222/bits/report.json":
        "6a19064f0145e9b41fa9fba5a823cdad10d49b77eebe92673210d04feaa8ed10",
    "qualification-semantics-20261222/bits/update.patch":
        "660253a0bc923b1a16e97f65f61334302ccbf0623e3259ccedbd5984e9c77f0b",
    "qualification-semantics-20261222/abi/report.json":
        "9c5b0aee1f450be5873bd48d0c5317caec5900cd8aa0945728e08d062ff90568",
    "qualification-semantics-20261222/choices/report.json":
        "d9e4cc7710458a4a01323e5ce18d3c7640778ca3929d1b90116b6e4a9a48f942",
}

SAIL = ("v8_base.sail","instrs64.sail","instrs32.sail")
BZHI = (b"  return bits & (UINT64_MAX >> (64 - len));\n",
        b"  return bits & safe_rshift(UINT64_MAX, 64 - len);\n")
SHIFT = b"""static fbits append_shift(const fbits x, const uint64_t n)
{
  return n >= 64 ? 0 : x << n;
}

"""
APPENDS = [(b"  rop.bits = (op1.bits << len) | op2;\n",b"  rop.bits = append_shift(op1.bits, len) | op2;\n"),
           (b"  rop.bits = (op1 << op2.len) | op2.bits;\n",
            b"  rop.bits = append_shift(op1, op2.len) | op2.bits;\n"),
           (b"  rop.bits = (op1.bits << op2.len) | op2.bits;\n",
            b"  rop.bits = append_shift(op1.bits, op2.len) | op2.bits;\n")]

# Operands outside a precondition: candidate output, shift diagnostic and proposed output.
OUTSIDE = {
    "bzhi-empty":("ffffffffffffffff","bzhi_u64","0"),
    "not-empty":("0 ffffffffffffffff","bzhi_u64","0 0"),
    "add-empty":("0 0","bzhi_u64","0 0"),
    "sub-empty":("0 0","bzhi_u64","0 0"),
    "append-ss-64":("64 123456789abcdef","append_ss","64 123456789abcdef"),
    "append-fs-64":("64 123456789abcdef","append_fs","64 123456789abcdef"),
    "append-sf-64":("64 123456789abcdef","append_sf","64 123456789abcdef"),
    "update-clear":("0",None,"0"),
    "undefined-width":("0 0",None,"0 0"),
    "equal-lengths":("1",None,"1"),
    "long-65":("65 0",None,"65 0"),
}
VALID = b"valid 564295 0\n"
TWO = "repair_clean(op1.bits, op1.len) && repair_clean(op2.bits, op2.len)"
ONE = "repair_clean(op.bits, op.len)"
# The C form of each Lean precondition, then of canonical operands.
PROBE = {
    "bzhi_u64":("1 <= len && len <= 64","true"),
    "safe_rshift":("true","true"),
    "append_sf":("len < 64 && op1.len + len <= 64","repair_clean(op1.bits, op1.len) && repair_clean(op2, len)"),
    "append_fs":("op2.len < 64 && len + op2.len <= 64","repair_clean(op1, len) && repair_clean(op2.bits, op2.len)"),
    "append_ss":("op2.len < 64 && op1.len + op2.len <= 64",TWO),
    **{k:("op1.len == op2.len && op1.len <= 64",TWO) for k in sites.BITWISE},
    "not_sbits":("1 <= op.len && op.len <= 64",ONE),
    **{k:("op1.len == op2.len && 1 <= op1.len && op1.len <= 64",TWO) for k in sites.ARITH[1:]},
    "shl_mach_int":("0 <= op2 && op2 < 64 && 0 <= op1 && op1 <= INT64_MAX >> op2","true"),
    "shr_mach_int":("0 <= op2 && op2 < 64","true"),
    "update_fbits":("n < 64","bit <= 1"),
    "undefined_sbits":("true","true"),
    "eq_bit":("true","a <= 1 && b <= 1"),
    "fbits_of_sbits":("op.len <= 64",ONE),
    "sbits_of_fbits":("len <= 64","repair_clean(op, len)"),
    "lbits_of_fbits":("len <= 64","repair_clean(op, len)"),
    "lbits_of_sbits":("op.len <= 64",ONE),
}
CONVERSIONS = {f"{b}_of_{a}":f"CONVERT_OF({b}, {a})" for b,a in
               (("fbits","sbits"),("sbits","fbits"),("lbits","fbits"),("lbits","sbits"))}
WORDS = 16000

# Same patch position with a wrong body, and the number of the 512 cases that must fail.
# The test uses the words 0, m, ~m and all ones for each position, with either new bit.
# Writing position n+1 is right only when both positions already hold the bit: 2 cases of 8.
# The others leave a set bit in place on clearing, or clear it on setting: 2 cases of 8 wrong.
MASK = b"UINT64_C(1) << n;"
MUTANTS = {
    "shifted input bit":(MASK,b"bit << n;",128),
    "neighbouring position":(MASK,b"UINT64_C(1) << ((n + 1) & 63);",384),
    "toggle":(b"op | mask : op & ~mask",b"op ^ mask : op & ~mask",128),
}
# Theorem, text, mutated text and the kind of edit. Lean must reject inside that theorem.
EDITS = [
    ("updateCorrect","then bit.getLsbD 0 else","then op.getLsbD i else","specification"),
    ("notCorrect","Rep r (~~~a)","Rep r a","specification"),
    ("subCorrect","Rep r (a - b)","Rep r (b - a)","specification"),
    ("appendSSCorrect","Rep r (a ++ b)","Rep r (b ++ a)","specification"),
    ("updateCorrect","(valid : n.toNat < 64)","(valid : n.toNat < 65)","precondition"),
    ("notCorrect","(pos : 1 ≤ w)","(pos : 0 ≤ w)","precondition"),
    ("bzhiCorrect","(pos : 1 ≤ w)","(pos : 0 ≤ w)","precondition"),
    ("appendSSCorrect","(short : v < 64)","(short : v < 65)","precondition"),
    ("shlMachCorrect","x.toInt * 2^n.toNat < 2^63)","x.toInt * 2^n.toNat < 2^64)","precondition"),
]
IMPORTS = """import RuntimeRepairDefects
import RuntimeRepairGuards
open NiuePay.RuntimeRepairFixed NiuePay.RuntimeRepairDefects NiuePay.RuntimeRepairGuards"""
FALSE = [
    "updateFbits 1 0 0 = some 1",
    "originalUpdate 1 0 0 = some 0",
    "(updateFbits 0 64 1).isSome = true",
    "(notSbits ⟨0,0⟩).isSome = true",
    "notSbits ⟨8,1⟩ = some ⟨8,1⟩",
    "notTarget undefinedSbits = undefinedSbits",
    "appendSS ⟨8,1⟩ ⟨4,2⟩ = some ⟨12,513⟩",
    "(appendSS ⟨0,0⟩ ⟨64,1⟩).isSome = true",
    "addSbits ⟨8,255⟩ ⟨8,1⟩ = some ⟨8,256⟩",
    "subSbits ⟨8,0⟩ ⟨8,1⟩ = some ⟨8,0xffffffffffffffff⟩",
    "subSbits ⟨8,2⟩ ⟨8,1⟩ = some ⟨8,255⟩",
    "longWord 1 65 = some 1",
    "eqSbits ⟨1,1⟩ ⟨2,1⟩ = false",
    "safeRshift 1 64 = some 1",
    "(shlMach 1 63).isSome = true",
    "shrMach (-1) 1 = some 0x7fffffffffffffff",
    "bzhiProposed 1 0 = some 1",
    "undefinedSbits.len = 8",
    "Fits 32 64",
    "Fits 1 (64 - 1 - 64)",
]

# Programs recorded before this candidate, with a generated entry point each one calls.
# They ran the original runtime. The three groups at the top are repeated here.
RECORDED = {
    "qualification-semantics-20261222/bits":("semantics_bits",["update_fbits"],"repeated"),
    "qualification-semantics-20261222/abi":("semantics_abi",[],"repeated"),
    "qualification-semantics-20261222/choices":("semantics_choices",["z__InitSystem","zstep_model"],"repeated"),
    "qualification-integrated-20261222/trials":("integrated_trials",["z__InitSystem","zstep_model"],"old runtime"),
    "qualification-integrated-20261222/policy-trials":("integrated_policy_trials",["zALUExceptionReturn"],"old runtime"),
    "qualification-integrated-20261222/float-trials":("integrated_float_trials",["z__InitSystem","zstep_model"],"old runtime"),
    "qualification-integrated-20261222/memory":("integrated_memory",["z__InitSystem","zstep_model"],"old runtime"),
    "qualification-integrated-20261222/retail":("integrated_retail",["armv9main"],"old runtime"),
    "qualification-closure-20261222/execution":("closure_state",["z__InitSystem","zstep_model"],"old runtime"),
    "qualification-closure-20261222/storage":("closure_storage",["z__InitSystem","zstep_model"],"old runtime"),
    "qualification-closure-20261222/vector":("closure_vector",["zFPToFixed"],"old runtime"),
    "qualification-closure-20261222/atomic":("closure_storage",["z__InitSystem","zstep_model"],"old runtime"),
    "qualification-concrete-20261222/ram":("concrete_ram",["z__InitSystem","zstep_model"],"old runtime"),
    "qualification-concrete-20261222/replay":("concrete_replay",["z__InitSystem","zstep_model"],"old runtime"),
    "qualification-concrete-20261222/supplement":("concrete_supplement",["z__InitSystem","zstep_model"],"old runtime"),
    "qualification-concrete-20261222/scalar":("concrete_scalar_trials",["z__InitSystem","zstep_model"],"old runtime"),
    "qualification-concrete-20261222/vector":("concrete_vector",["z__InitSystem","zstep_model"],"old runtime"),
}


def unified(before,after):
    return "".join(difflib.unified_diff(before.decode().splitlines(True),
        after.decode().splitlines(True),fromfile="a/lib/sail.c",tofile="b/lib/sail.c")).encode()


def swap(text,before,after,count=1):
    check(text.count(before)==count,f"expected {count} of {before!r}")
    return text.replace(before,after)


def propose(source):
    """Further edits, kept as a patch and never linked into the candidate."""
    result = swap(source,*BZHI)
    for pair in APPENDS:
        result = swap(result,*pair)
    return swap(result,b"sbits append_sf(const sbits op1,",SHIFT+b"sbits append_sf(const sbits op1,")


def body(source,name):
    """Text between the braces of one runtime function."""
    head = r"^(?:static )?\w+ "+re.escape(name)+r"\([^\n]*\)\n\{\n(.*?)^\}"
    found = re.findall(head,source.decode(),re.M|re.S)
    check(len(found)==1,"runtime function "+name)
    return found[0]


def transcriptions(files,original,candidate,proposal):
    """The C quoted above each Lean definition is the C that is compiled."""
    quoted = {}
    for text in files.values():
        for kind,name,c in re.findall(r"^/- ([CP]) ([^\n]+)\n(.*?)^-/$",text,re.M|re.S):
            source,key = (proposal,name) if kind=="P" else (candidate,name)
            if name=="original update_fbits":
                source,key = original,"update_fbits"
            check(body(source,key)==c,"transcribed text differs from the source of "+name)
            quoted[kind+" "+name] = digest(c.encode())
    check(len(quoted)==25,"transcription inventory")
    return quoted


def observed(raw):
    """A Lean table of the operands and results printed by the linked helper test."""
    names = ("longWord sbitsOfFbits xorSbits orSbits andSbits eqSbits neqSbits bzhi notSbits addSbits "
             "subSbits appendSS appendFS appendSF safeRshift shrMach shlMach updateFbits eqBit "
             "undefinedSbits").split()
    rows = [r.split() for r in raw.decode().splitlines()]
    check(len(rows)==329 and {r[0] for r in rows}==set(names),"helper rows")
    lines = ",\n  ".join(f"⟨{names.index(r[0])}, ⟨{r[1]},{r[2]}⟩, ⟨{r[3]},{r[4]}⟩, ⟨{r[5]},{r[6]}⟩⟩" for r in rows)
    return f"""import RuntimeRepairFixed

/-! Generated from the output of the linked helper test on the candidate runtime. This compares
    the Lean definitions with compiled code on {len(rows)} operand rows. It does not extend past them. -/
namespace NiuePay.RuntimeRepairRows
open NiuePay.RuntimeRepairFixed
set_option autoImplicit false

structure Row where
  op : Nat
  a : SBits
  b : SBits
  r : SBits

def word (x : Word) : SBits := ⟨0, x⟩
def truth (x : Bool) : SBits := word (if x then 1 else 0)

def run (op : Nat) (a b : SBits) : Option SBits :=
  match op with
  | 0 => (longWord a.bits a.len).map (⟨a.len, ·⟩)
  | 1 => some (sbitsOfFbits a.bits a.len)
  | 2 => some (xorSbits a b)
  | 3 => some (orSbits a b)
  | 4 => some (andSbits a b)
  | 5 => some (truth (eqSbits a b))
  | 6 => some (truth (neqSbits a b))
  | 7 => (bzhi a.bits a.len).map (⟨a.len, ·⟩)
  | 8 => notSbits a
  | 9 => addSbits a b
  | 10 => subSbits a b
  | 11 => appendSS a b
  | 12 => appendFS a.bits a.len b
  | 13 => appendSF a b.bits b.len
  | 14 => (safeRshift a.bits b.bits).map word
  | 15 => (shrMach a.bits b.bits).map word
  | 16 => (shlMach a.bits b.bits).map word
  | 17 => (updateFbits a.bits b.bits a.len).map word
  | 18 => some (truth (eqBit a.bits b.bits))
  | 19 => some undefinedSbits
  | _ => none

def rows : List Row := [
  {lines}]

theorem agrees : rows.all (fun x => decide (run x.op x.a x.b = some x.r)) = true := by
  decide +kernel

#print axioms agrees
end NiuePay.RuntimeRepairRows
"""


def compiler(folder,gmp,sources,output,flags=()):
    subprocess.run(["/usr/bin/clang","-Wl,-reproducible","-O0","-DHAVE_SETCONFIG",*flags,
                    "-I",gmp/"include",*sources,"-L",gmp/"lib","-lgmp","-lz","-o",output],
                   cwd=folder,check=True,stderr=subprocess.PIPE)


def link(folder,gmp,program,obj,runtime,flags=()):
    """Same command as integrated_build.link, for a runtime with a different identity."""
    folder.mkdir()
    for name,data in runtime.items():
        (folder/name).write_bytes(data)
    (folder/"trial.c").write_bytes(program)
    (folder/"armv9.o").write_bytes(obj)
    compiler(folder,gmp,["trial.c",*build.SOURCES,"armv9.o"],"trial",flags)
    return folder/"trial"


def output(exe,*args):
    cp = subprocess.run([exe,*args],cwd=exe.parent,capture_output=True,check=True,timeout=900)
    check(not cp.stderr,"unexpected diagnostic "+cp.stderr.decode()[:300])
    return cp.stdout


def choice_header(harness):
    template = read(HERE/"mops_observer/choices.c.in",1<<20)
    prefix = template.split(b"@DECLARATIONS@\n")[1].split(b"@REGS@")[0]
    check(prefix and harness.count(prefix)==1,"ambiguous reset driver")
    return harness.split(prefix)[0]


def complete(folder,gmp,model,runtime):
    """Compile the whole model beside the candidate headers and link the emulator."""
    folder.mkdir()
    (folder/"armv9.c").write_bytes(model)
    for name,data in runtime.items():
        if name.endswith(".h"):
            (folder/name).write_bytes(data)
    subprocess.run(["/usr/bin/clang","-I",gmp/"include","-DHAVE_SETCONFIG","-O0","-w",
                    "-Dmain=armv9main","-c","armv9.c"],cwd=folder,check=True)
    obj = read(folder/"armv9.o",128<<20)
    return obj,link(folder/"link",gmp,build.MAIN,obj,runtime).read_bytes()


def listing(folder,gmp,runtime):
    folder.mkdir()
    for name,data in runtime.items():
        (folder/name).write_bytes(data)
    result = {}
    for name in runtime:
        if name.endswith(".c"):
            subprocess.run(["/usr/bin/clang","-I",gmp/"include","-O0","-DHAVE_SETCONFIG","-w",
                            "-S","-emit-llvm",name,"-o",name+".ll"],cwd=folder,check=True)
            result[name+".ll"] = (folder/(name+".ll")).read_bytes()
    return result


def instrument(source,probe):
    """Count helper calls and operands outside each precondition in a copy of the candidate."""
    text = source.decode()
    for name,(inside,clean) in PROBE.items():
        c = CONVERSIONS.get(name,name)
        heads = re.findall(r"^\w+ "+re.escape(c)+r"\([^\n]*\)\n\{\n",text,re.M)
        check(len(heads)==1,"probe position "+name)
        text = text.replace(heads[0],heads[0]+f"  repair_note(REPAIR_{name}, {inside}, {clean});\n")
    first = "uint64_t bzhi_u64("
    return swap(text,first,"#define REPAIR_RUNTIME\n"+probe+first).encode()


ASSERT = re.compile(rb"(@__assert_rtn\(ptr noundef @__func__\.\w+, ptr noundef @[\w.]+, i32 noundef )(\d+)")


def compare(old,new,removed):
    """Only update_fbits changes. Later assertions carry a line number, which moves with the patch."""
    check(old.keys()==new.keys(),"different runtime functions")
    different = {k for k in old if old[k]!=new[k]}
    check(b"update_fbits" in different and removed==3,"missing edit")
    moved = {}
    for k in sorted(different-{b"update_fbits"}):
        shifted = ASSERT.sub(lambda m: m[1]+str(int(m[2])-removed).encode(),old[k])
        check(shifted==new[k],"other listing edit "+k.decode())
        moved[k.decode()] = [[int(m[2]),int(m[2])-removed] for m in ASSERT.finditer(old[k])]
    return dict(body=["update_fbits"],assertionLines=moved)


SYMBOL = re.compile(rb"@([\w.]+)")


def references(modules):
    """Every function named in the body of each function, over the generated and runtime code."""
    graph = {}
    for raw in modules:
        for name,b in ir.definitions(raw).items():
            graph.setdefault(name,set()).update(SYMBOL.findall(b.split(b"\n",1)[1]))
    return graph


def imports(module):
    """Text of a driver and of the local modules it imports."""
    # Keep the issued names in the historical report. Inspect today's
    # entry points for the corresponding retail, storage, RAM and exception modes.
    current = {"integrated_retail": "regenerated_run",
               "integrated_trials": "integrated_build",
               "integrated_policy_trials": "integrated_build",
               "concrete_scalar_trials": "integrated_proof",
               "concrete_vector": "integrated_float_trials",
               "closure_vector": "integrated_float_trials",
               "semantics_abi": "semantics_ir",
               "integrated_memory": "integrated_proof",
               "semantics_choices": "integrated_proof",
               "closure_storage": "closure_execution",
               "concrete_ram": "concrete_replay",
               "concrete_supplement": "concrete_replay"}
    seen,todo = {},[current.get(module, module)]
    while todo:
        k = todo.pop()
        path = HERE/(k+".py")
        if k in seen or not path.is_file():
            continue
        seen[k] = path.read_text()
        todo += re.findall(r"^\s*(?:import|from) (\w+)",seen[k],re.M)
    if "concrete_replay" in seen:
        seen["concrete_trace.c"] = (HERE/"concrete_trace.c").read_text()
        for path in sorted((HERE/"concrete_abi"/"src").glob("*.mkt")):
            seen[str(path.relative_to(HERE))] = path.read_text()
    if module in ("concrete_replay","concrete_ram"):
        seen["concrete_replay.sh"] = (HERE/"concrete_replay.sh").read_text()
        for path in sorted((HERE/"concrete_events"/"src").glob("*.mkt")):
            seen[str(path.relative_to(HERE))] = path.read_text()
    if module=="concrete_supplement":
        for name in ("concrete_supplement.sh", "concrete_runs/src/main.mkt",
                     "concrete_runs/src/targets.mkt", "concrete_runs/src/traces.mkt"):
            seen[name] = (HERE/name).read_text()
    if module=="integrated_retail":
        for name in ("integrated_runner.sh", "retail_views/src/main.mkt", "sail_snapshot/src/observer.mkt"):
            seen[name] = (HERE/name).read_text()
    if module=="integrated_policy_trials":
        seen["joint_trials/Trap.c.in"] = (HERE/"joint_trials/Trap.c.in").read_text()
    if module in ("integrated_memory","semantics_choices"):
        for path in sorted((HERE/"memory_receipt"/"src").glob("*.mkt")):
            seen[str(path.relative_to(HERE))] = path.read_text()
    if module=="integrated_memory":
        seen["mops_observer/driver.c.in"] = (HERE/"mops_observer/driver.c.in").read_text()
    if module=="semantics_choices":
        seen["mops_observer/choices.c.in"] = (HERE/"mops_observer/choices.c.in").read_text()
        seen["overlap_choices/src/main.mkt"] = (HERE/"overlap_choices/src/main.mkt").read_text()
    if module=="concrete_scalar_trials":
        seen["scalar_samples/driver.c.in"] = (HERE/"scalar_samples/driver.c.in").read_text()
    if module=="closure_vector":
        seen["fixed_closure/src/callers.mkt"] = (HERE/"fixed_closure/src/callers.mkt").read_text()
    return seen


def dependencies(mods,tags):
    """Which programs can reach update_fbits, from the symbols in the listings."""
    target = b"update_fbits"
    runtime = [v for k,v in mods.items() if k!="armv9.ll"]
    inside = {k.decode() for raw in runtime for k,b in ir.definitions(raw).items() if target in SYMBOL.findall(b)}
    check(not inside,"runtime caller of the edited function "+str(inside))
    graph = references(mods.values())
    generated = ir.definitions(mods["armv9.ll"])
    direct = {k for k,b in generated.items() if b"@update_fbits(" in b}
    back = {}
    for k,vs in graph.items():
        for v in vs:
            back.setdefault(v,set()).add(k)
    reaching = ir.reachable(back,direct) & generated.keys()
    recorded = {}
    for folder,(module,entries,state) in RECORDED.items():
        text = "\n".join(v for v in imports(module).values())
        for e in entries:
            check(e.encode() in graph and re.search(r"\b"+e+r"\b",text),f"entry {e} of {module}")
        reach = [e for e in entries if target in ir.reachable(graph,[e.encode()])]
        recorded[folder] = dict(driver=module,entries=entries,reaches=reach,runtime=state)
    # The exception trial has its own main, so walk the program itself.
    own = references([tags])
    merged = {k:graph.get(k,set())|own.get(k,set()) for k in graph.keys()|own.keys()}
    merged[b"main"] = own[b"main"]
    seen = ir.reachable(merged,[b"main"])
    check(target not in seen,"exception trial reaches the edited function")
    recorded["qualification-semantics-20261222/abi"]["reachable"] = len(seen & merged.keys())
    old = [k for k,v in recorded.items() if v["runtime"]=="old runtime"]
    check(all(recorded[k]["reaches"]==recorded[k]["entries"] for k in old),"misclassified execution")
    # These drivers read the generated listing or tables derived from it, and no runtime file.
    static = {}
    text = (HERE/"semantics_link.py").read_text()
    for package,plan in (("semantics_records","cases"),("pending_writes","claims"),
                         ("decoder_cover","claims"),("flow_paths","claims")):
        text += (HERE/package/"src/main.mkt").read_text()
        text += (HERE/package/(plan+".json")).read_text()
    for part in ("src/binary.mkt","Batch.lean.in","SemanticsLinkRows.lean.in"):
        text += (HERE/"flow_paths"/part).read_text()
    for suffix in ("Names","Chunk","Tables"):
        text += (HERE/"decoder_cover"/("SemanticsDecode"+suffix+".lean.in")).read_text()
    check(not re.search(r"sail\.c|SOURCES|RUNTIME|build\.link\(|usr/bin/clang|ir\.MODULES\.items",text),
          "static driver reads the runtime")
    for k in ("semantics_flow","semantics_pending","semantics_decode","semantics_link","semantics_reached"):
        static[k] = "generated listing or flow table only"
    return dict(direct=len(direct),reaching=len(reaching),generated=len(generated),
                runtimeCallers=sorted(inside),recorded=recorded,static=static)


def lean_controls(root,lean,files):
    """Each edited specification or precondition must fail within its own theorem."""
    root.mkdir()
    env = dict(os.environ,LEAN_PATH=str(root),LEAN_NUM_THREADS="1")
    text = files["RuntimeRepairFixed"]
    result = []
    for name,before,after,kind in EDITS:
        start = text.index("\ntheorem "+name+" ")+1
        end = text.index("\n\n",start)
        block = swap(text[start:end],before,after)
        changed = text[:start]+block+text[end:]
        first = changed.count("\n",0,start)+1
        last = first+block.count("\n")
        (root/"Mutant.lean").write_text(changed)
        cp = subprocess.run([lean/"lean","-j1","-DwarningAsError=true","Mutant.lean"],cwd=root,env=env,
                            stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        lines = [int(n) for n in re.findall(r"^Mutant\.lean:(\d+):\d+: error",cp.stdout,re.M)]
        check(cp.returncode and lines and first<=min(lines)<=last,
              f"{kind} control {name} not rejected in place {lines[:3]} {first}-{last}")
        check(f".{name}' depends on axioms: [" in cp.stdout and "sorryAx" in
              next(l for l in cp.stdout.splitlines() if f".{name}'" in l),"control was admitted "+name)
        result.append([kind,name,before,after])
    return result


def native(root,a,model,variant,original,candidate,proposal,obj,harness,expected):
    """Everything that runs compiled code."""
    gmp = a.gmp.resolve()
    result = {}
    print("two complete builds",flush=True)
    first,exe = complete(root/"one",gmp,model,candidate)
    second,again = complete(root/"two",gmp,model,candidate)
    check(first==second==obj and digest(first)==policy.OBJECT,"object changed with the runtime")
    check(exe==again,"candidate link is not reproducible")
    result["executable"] = digest(exe)
    before = link(root/"before",gmp,build.MAIN,obj,original)
    check(digest(before.read_bytes())==policy.EXECUTABLE,"original link control")
    for path in (root/"one/link/trial",before):
        cp = subprocess.run([path,"--help"],check=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        check(digest(cp.stdout)=="88431e70b862a9aaffd1c31726f77d98427abca07b5a87a5df403d7dee7413c0",
              "emulator interface")
    print("bit, exception and reset trials",flush=True)
    driver = read(HERE/"semantics_bits.c",1<<20)
    check(output(link(root/"bits0",gmp,driver,obj,original))==bits.OUTPUT[0],"original bit cases")
    check(output(link(root/"bits1",gmp,driver,obj,candidate))==bits.OUTPUT[1],"candidate bit cases")
    source = ir.abi_driver(model,a.semantics)
    check(output(link(root/"tags",gmp,source,obj,candidate))==ir.ABI_OUTPUT,"exception round trip")
    subprocess.run(["/usr/bin/clang","-I",gmp/"include","-O0","-DHAVE_SETCONFIG","-w","-S","-emit-llvm",
                    "trial.c","-o","trial.ll"],cwd=root/"tags",check=True)
    result["tags.ll"] = (root/"tags/trial.ll").read_bytes()
    alt = root/"alternate"
    alt.mkdir()
    (alt/"armv9.c").write_bytes(variant)
    for name,data in candidate.items():
        if name.endswith(".h"):
            (alt/name).write_bytes(data)
    subprocess.run(["/usr/bin/clang","-I",gmp/"include","-DHAVE_SETCONFIG","-O0","-w",
                    "-Dmain=armv9main","-c","armv9.c"],cwd=alt,check=True)
    other = read(alt/"armv9.o",128<<20,memory.MEMORY["alternate_object"])
    result["resets"] = {k:memory.choice_native(root/("reset-"+k),gmp,harness,o,candidate,expected[k])
                        for k,o in (("policy",obj),("alternate",other))}
    print("helper trials",flush=True)
    text = read(HERE/"runtime_repair_helpers.c",1<<20)
    versions = {"original":original,"candidate":candidate,"proposed":proposal}
    helpers = {}
    for name,runtime in versions.items():
        plain = link(root/("helpers-"+name),gmp,text,obj,runtime)
        checked = link(root/("shift-"+name),gmp,text,obj,runtime,["-fsanitize=shift"])
        row = dict(valid=output(plain,"valid").decode())
        check(output(checked,"valid").decode()==row["valid"],"diagnostic on defined operands")
        check(name=="original" or row["valid"].encode()==VALID,"defined operands "+name+row["valid"])
        if name=="candidate":
            result["rows.txt"] = output(plain,"rows")
            check(output(checked,"rows")==result["rows.txt"],"diagnostic on table operands")
        cases = {}
        for k in OUTSIDE:
            seen = output(plain,k).decode().rstrip("\n")
            cp = subprocess.run([checked,k],cwd=checked.parent,capture_output=True,check=True)
            notes = [l for l in cp.stderr.decode().splitlines() if "runtime error" in l]
            check(cp.stdout.decode().rstrip("\n")==seen and len(notes)<2,"diagnostic changed the result")
            cases[k] = [seen,where(runtime["sail.c"],notes[0]) if notes else None]
        row["outside"] = cases
        helpers[name] = row
    for k,(seen,place,fixed) in OUTSIDE.items():
        check(helpers["candidate"]["outside"][k]==[seen,place],"candidate operand "+k)
        check(helpers["proposed"]["outside"][k]==[fixed,None],"proposed operand "+k)
        want = [seen,place] if k!="update-clear" else ["1",None]
        check(helpers["original"]["outside"][k]==want,"original operand "+k)
    result["helpers"] = helpers
    print("patch controls",flush=True)
    result["mutants"] = {}
    for k,(old,new,failures) in MUTANTS.items():
        changed = candidate|{"sail.c":swap(candidate["sail.c"],old,new)}
        check(digest(changed["sail.c"])!=PINS["sail.c"],"mutated patch kept its identity")
        got = output(link(root/("mutant-"+k.replace(" ","-")),gmp,driver,obj,changed)).split()
        check(got[:2]==[b"fixed",b"512"] and int(got[2])==failures,f"mutated patch {k} {got[:4]}")
        result["mutants"][k] = failures
    print("operand probe",flush=True)
    probe = read(HERE/"runtime_repair_probe.c",1<<20).decode()
    head = choice_header(harness)
    registers = ", ".join(f"&zR{r}" for r in range(31))
    program = head+probe.replace("REGS",registers).encode()
    exe = link(root/"probe",gmp,program,obj,candidate|{"sail.c":instrument(candidate["sail.c"],probe)})
    result["probe.txt"] = output(exe,str(WORDS))
    return result


def where(source,note):
    """Name the runtime function containing a sanitizer diagnostic."""
    m = re.match(r"sail\.c:(\d+):\d+: runtime error: shift exponent 64 is too large for 64-bit type",note)
    check(m,"other diagnostic "+note)
    lines = source.decode().splitlines()[:int(m[1])]
    return next(re.match(r"\w+ (\w+)\(",l)[1] for l in reversed(lines) if re.match(r"\w+ \w+\(",l))


def probe_table(raw):
    lines = raw.decode().splitlines()
    m = re.fullmatch(r"words (\d+) returned (\d+) exception (\d+) exit (\d+) signal (\d+)",lines[0])
    check(m and int(m[1])==WORDS==sum(map(int,m.groups()[1:])),"probe programs")
    rows = {k:list(map(int,v)) for k,*v in (l.split() for l in lines[1:])}
    check(rows.keys()==PROBE.keys(),"probe inventory")
    check(all(v[1]==v[2]==0 for v in rows.values()),"operand outside a precondition was observed")
    return dict(programs=lines[0],calls={k:v[0] for k,v in rows.items()})


def static_controls(table,model,sail,files,original,candidate,proposal):
    """Controls on the source text steps. Each must fail with the named message."""
    result = []
    def reject(what,message,act):
        try:
            act()
        except ValueError as e:
            check(str(e).startswith(message),f"control {what} failed elsewhere: {e}")
            result.append([what,message])
            return
        check(False,"control accepted "+what)
    for k,(old,new,_) in MUTANTS.items():
        reject("patch: "+k,"transcribed text differs from the source of update_fbits",
               lambda: transcriptions(files,original,swap(candidate,old,new),proposal))
    reject("patch applied twice","single bit primitive changed",lambda: bits.repair(candidate))
    guard = "assert(constraint('size - 1 < 32));"
    reject("precondition: removed Sail guard","changed guard execute_aarch32_instrs_CRC32_Op_A_txt",
           lambda: sites.settle(table,sail.replace(guard,"")))
    reject("precondition: narrower shift","unsettled operands shl_mach_int",
           lambda: sites.settle(table,sail,lambda n,t: sites.within(n,t) and (n!="shl_mach_int" or t[1]<16)))
    start = model.index(b"update_fbits(")
    end = model.index(b";",start)
    call = swap(model[start:end],b"INT64_C(0)",b"INT64_C(1)")
    reject("call site: other index","update operand or index",
           lambda: sites.updates((model[:start]+call+model[end:]).decode()))
    return result


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--evidence",type=Path,required=True,help="folder with the recorded qualification packets")
    for key in ("gmp","lean-bin"):
        p.add_argument("--"+key,type=Path)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--out",type=Path)
    mode.add_argument("--archive",type=Path)
    a = p.parse_args()
    check(bool(a.out)==bool(a.gmp)==bool(a.lean_bin),"use --gmp and --lean-bin with --out")
    e = a.evidence
    packet,arm = e/"qualification-sail-20261221",e/"qualification-dispatch-20261221/arm64"
    a.semantics,integrated = e/"qualification-semantics-20261222",e/"qualification-integrated-20261222"
    stage = e/"armv9-policy-20261222"
    drift = {}

    def pinned(name,raw):
        """Compare with the recorded identity, collecting all differences before failing."""
        got = digest(raw)
        if PINS.get(name)!=got:
            drift[name] = got
        return raw

    # Pinned inputs and the one edit.
    model,original,_,_ = policy.inputs(packet,arm)
    check({k:digest(v) for k,v in original.items()}==build.RUNTIME,"original runtime")
    fixed,patch = bits.repair(original["sail.c"])
    check(read(a.semantics/"bits/update.patch",1<<20)==patch,"different recorded patch")
    pinned("sail.c",fixed)
    pinned("update.patch",patch)
    candidate = original|{"sail.c":fixed}
    further = propose(fixed)
    pinned("proposed sail.c",further)
    proposal = pinned("proposal.patch",unified(fixed,further))
    kept = {k:digest(read(e/k,512<<20)) for k in ORIGINALS}
    check(kept==ORIGINALS,"original artifacts")
    files = {k:read(HERE/(k+".lean"),1<<20).decode() for k in MODULES}
    quoted = transcriptions(files,original["sail.c"],fixed,further)
    root = packet/"inputs/new/arm-v9.4-a/src"
    sail = "\n".join(read(root/k,16<<20).decode() for k in SAIL)
    print("call-site bounds",flush=True)
    table = sites.collect(model)
    found = sites.settle(table,sail)

    # Listings: only sail.c.ll may differ, and there only the edited function.
    before = {}
    for k,h in ir.MODULES.items():
        before[k] = ir.restore(a.semantics/"ir"/(k+".gz"))
        check(digest(before[k])==h,"original listing "+k)
    temporary = TemporaryDirectory() if a.out else None
    results = {}
    if a.out:
        work = Path(temporary.name).resolve()
        obj = policy.verify_folder(stage,model,original)
        _,artifacts,_,_,variant,_ = memory.choice_inputs(packet,arm,integrated)
        fresh = listing(work/"listing",a.gmp.resolve(),candidate)
        check(all(fresh[k]==before[k] for k in fresh if k!="sail.c.ll"),"unrelated listing changed")
        new = fresh["sail.c.ll"]
        results = native(work,a,model,variant,original,candidate,candidate|{"sail.c":further},obj,
                         artifacts["trial.c"],memory.choice_samples())
        tags = results.pop("tags.ll")
        rows,probe = results.pop("rows.txt"),results.pop("probe.txt")
    else:
        new = gzip.decompress(read(a.archive/"sail.c.ll.gz",1<<20))
        tags = gzip.decompress(read(a.archive/"tags.ll.gz",16<<20))
        rows,probe = [read(a.archive/k,1<<20) for k in ("rows.txt","probe.txt")]
        results = json.loads(read(a.archive/"native.json",1<<20))
    for name,raw in (("sail.c.ll",new),("tags.ll",tags),("rows.txt",rows),("probe.txt",probe),
                     ("native.json",serialized(results))):
        pinned(name,raw)
    old_defs,new_defs = ir.definitions(before["sail.c.ll"]),ir.definitions(new)
    changed = compare(old_defs,new_defs,original["sail.c"].count(b"\n")-fixed.count(b"\n"))
    mods = before|{"sail.c.ll":new}

    print("control flow and pointer walks",flush=True)
    flow,walk = ir.extract(mods)
    check(digest(flow)==ir.FLOW,"different control flow table")
    recorded = json.loads(read(a.semantics/"ir/report.json",1<<20,ir.REPORT))
    check(json.loads(serialized(walk["runtime"]))==recorded["runtime"],"different runtime walk")
    # The same function that walks the recorded folder, applied to the repaired listings.
    pointers,uses = inspect(mods)
    for k,v in (("pointers",pointers),("sites",uses)):
        check(serialized(v)==read(a.semantics/"bits"/(k+".json"),16<<20),"different "+k)
    links = dependencies(mods,tags)
    calls = counts(ir.definitions(before["armv9.ll"]),found)
    controls = dict(static=static_controls(table,model,sail,files,original["sail.c"],fixed,further))
    files["RuntimeRepairRows"] = observed(rows)
    if a.out:
        results = json.loads(serialized(results))
        print("Lean controls",flush=True)
        controls["lean"] = lean_controls(work/"mutants",a.lean_bin.resolve(),files)
        temporary.cleanup()
    else:
        controls["lean"] = [[kind,name,x,y] for name,x,y,kind in EDITS]
    check(not drift,"new identities "+json.dumps(drift,indent=1))
    report = dict(model=policy.MODEL,object=policy.OBJECT,pins=PINS,
        executable=dict(original=policy.EXECUTABLE,candidate=results["executable"]),
        runtime={k:digest(v) for k,v in candidate.items()},originalRuntime=build.RUNTIME,
        originals=ORIGINALS,transcriptions=quoted,flow=ir.FLOW,runtimeWalk=walk["runtime"],
        changedFunctions=changed,probe=probe_table(probe),status="candidate, not the qualified runtime")
    proof.seal(a,REPORT,files,dict(sites=found,dependencies=links,controls=controls,calls=calls,native=results),
        report,IMPORTS,FALSE,{"update.patch":patch,"proposal.patch":proposal,"rows.txt":rows,"probe.txt":probe,
        "sail.c.ll.gz":gzip.compress(new,compresslevel=9,mtime=0),
        "tags.ll.gz":gzip.compress(tags,compresslevel=9,mtime=0),
        "runtime_repair_helpers.c":read(HERE/"runtime_repair_helpers.c",1<<20),
        "runtime_repair_probe.c":read(HERE/"runtime_repair_probe.c",1<<20)})
    check({k:digest(read(e/k,512<<20)) for k in ORIGINALS}==ORIGINALS,"original artifacts were modified")
    print("candidate runtime",PINS["sail.c"],"executable",results["executable"])


def inspect(mods):
    """semantics_bits.inspect with the listings already in memory."""
    defs = {k:ir.definitions(v) for k,v in mods.items()}
    funcs = defs.pop("armv9.ll")
    roots = {c for b in funcs.values() for c in bits.ALLOC.findall(b)}
    first,loads = bits.pointers(funcs,roots)
    index,duplicates = dict(funcs),set()
    for m in defs.values():
        duplicates.update(index.keys() & m.keys())
        index.update(m)
    graph = bits.forwarding(index,first)
    check(not {n.encode() for n in graph["closure"]} & duplicates,"ambiguous definition")
    uses,table = bits.sites(funcs,roots)
    return dict(calls={k.decode():n for k,n in first.items()},loads=loads,scratch=len(roots),
                forwarding=graph,uses=uses),table


def counts(funcs,found):
    """Call counts in the pinned listing, compared with those of the C text analysis."""
    symbols = {"convert_fbits_of_sbits":None,"convert_sbits_of_fbits":"CONVERT_OF(sbits, fbits)",
               "convert_lbits_of_fbits":"CONVERT_OF(lbits, fbits)","convert_lbits_of_sbits":sites.MIXED,
               "safe_rshift":None,"update_fbits":None,"undefined_sbits":None,"eq_bit":None,"bzhi_u64":None}
    symbols.update({k:k for k in sites.HELPERS if "(" not in k})
    text = b"\n".join(funcs.values())
    result = {k:len(re.findall(rb" call [^\n@]*@"+k.encode()+rb"\(",text)) for k in symbols}
    for k,name in symbols.items():
        if name:
            row = found["helpers"][name]
            total = sum(row.get(x,0) for x in ("bounded","guarded","unsettled"))
            check(total==result[k],f"call count {k} {total} {result[k]}")
    check(result["update_fbits"]==sum(found["updates"].values()) and
          result["undefined_sbits"]==found["undefined"]["count"],"special call counts")
    return result


if __name__=="__main__":
    main()
